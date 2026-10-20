"""Immutable, content-addressed skein work and checkpoints (standard library).

Bindings name mathematical work. Attempts and verification are separate events.
Retained facts are immutable; checkpoint_retention alone may atomically retire
obsolete checkpoint generations. No mutable 'latest checkpoint' pointer is used.
"""
import hashlib
import json
import sqlite3
import os
import threading
from contextlib import contextmanager, closing
from pathlib import Path


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True)


def digest(value):
    return hashlib.sha256(canonical(value).encode()).hexdigest()


class _FactBatch:
    """Bounded immutable transactions; a failed batch publishes no pending facts."""
    def __init__(self, store, max_bytes):
        if max_bytes < 1: raise ValueError('positive batch byte limit required')
        self.store, self.max_bytes = store, max_bytes
        self.pending, self.size = [], 0

    def put(self, task, kind, slot, value):
        payload = canonical(value)
        size = len(payload.encode())
        if self.pending and self.size + size > self.max_bytes: self.flush()
        self.pending.append((task, kind, slot, payload)); self.size += size
        if self.size >= self.max_bytes: self.flush()
        return hashlib.sha256(payload.encode()).hexdigest()

    def flush(self):
        if self.pending:
            self.store.transact([], _encoded=self.pending)
            self.pending, self.size = [], 0


class Store:
    def __init__(self, path):
        from parallel_backend import route, routing_identity
        self.path, self.parent_path = route(path)
        self._routed_identity = routing_identity()
        self._session_owner = None
        self._session_db = None
        self._session_depth = 0
        self._session_active = False
        Path(self.path).parent.mkdir(parents=True, exist_ok=True)
        with self.connect() as db:
            db.executescript('''
            CREATE TABLE IF NOT EXISTS skein_transactions (
              hash TEXT PRIMARY KEY, payload TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS skein_objects (
              hash TEXT PRIMARY KEY, payload TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS skein_bindings (
              task TEXT NOT NULL, kind TEXT NOT NULL, slot TEXT NOT NULL,
              object_hash TEXT NOT NULL REFERENCES skein_objects(hash),
              created REAL NOT NULL, PRIMARY KEY(task,kind,slot));
            CREATE TABLE IF NOT EXISTS skein_events (
              id INTEGER PRIMARY KEY AUTOINCREMENT, task TEXT NOT NULL,
              kind TEXT NOT NULL, payload TEXT NOT NULL, created REAL NOT NULL);
            ''')
            for table in ('skein_objects', 'skein_bindings', 'skein_events', 'skein_transactions'):
                for operation in ('UPDATE', 'DELETE'):
                    db.execute('CREATE TRIGGER IF NOT EXISTS %s_no_%s BEFORE %s ON %s '
                               "BEGIN SELECT RAISE(ABORT,'append-only skein store'); END"
                               % (table, operation.lower(), operation, table))
            # REPLACE can bypass DELETE triggers on connections with recursive
            # triggers disabled. Guard inserts as well, including outside callers.
            db.executescript('''
            CREATE TRIGGER IF NOT EXISTS skein_transactions_same BEFORE INSERT ON skein_transactions
              WHEN EXISTS(SELECT 1 FROM skein_transactions WHERE hash=NEW.hash AND payload=NEW.payload)
              BEGIN SELECT RAISE(IGNORE); END;
            CREATE TRIGGER IF NOT EXISTS skein_transactions_conflict BEFORE INSERT ON skein_transactions
              WHEN EXISTS(SELECT 1 FROM skein_transactions WHERE hash=NEW.hash AND payload!=NEW.payload)
              BEGIN SELECT RAISE(ABORT,'immutable transaction conflict'); END;
            CREATE TRIGGER IF NOT EXISTS skein_objects_same BEFORE INSERT ON skein_objects
              WHEN EXISTS(SELECT 1 FROM skein_objects WHERE hash=NEW.hash AND payload=NEW.payload)
              BEGIN SELECT RAISE(IGNORE); END;
            CREATE TRIGGER IF NOT EXISTS skein_objects_conflict BEFORE INSERT ON skein_objects
              WHEN EXISTS(SELECT 1 FROM skein_objects WHERE hash=NEW.hash AND payload!=NEW.payload)
              BEGIN SELECT RAISE(ABORT,'immutable object conflict'); END;
            CREATE TRIGGER IF NOT EXISTS skein_bindings_same BEFORE INSERT ON skein_bindings
              WHEN EXISTS(SELECT 1 FROM skein_bindings WHERE task=NEW.task AND kind=NEW.kind
                          AND slot=NEW.slot AND object_hash=NEW.object_hash)
              BEGIN SELECT RAISE(IGNORE); END;
            CREATE TRIGGER IF NOT EXISTS skein_bindings_conflict BEFORE INSERT ON skein_bindings
              WHEN EXISTS(SELECT 1 FROM skein_bindings WHERE task=NEW.task AND kind=NEW.kind
                          AND slot=NEW.slot AND object_hash!=NEW.object_hash)
              BEGIN SELECT RAISE(ABORT,'immutable binding conflict'); END;
            CREATE TRIGGER IF NOT EXISTS skein_events_replace BEFORE INSERT ON skein_events
              WHEN EXISTS(SELECT 1 FROM skein_events WHERE id=NEW.id)
              BEGIN SELECT RAISE(ABORT,'immutable event conflict'); END;
            ''')

    def _ensure_route(self):
        from parallel_backend import route, routing_identity
        if self._session_owner is not None and self._session_owner != (os.getpid(),threading.get_ident()):
            raise RuntimeError('store session cannot cross a thread or process boundary')
        if self._routed_identity != routing_identity():
            path,parent = route(self.parent_path or self.path)
            self.__init_routed(path,parent)

    def __init_routed(self, path, parent):
        # Initialize a new shard without routing its already resolved path.
        from parallel_backend import StoreRouting
        with StoreRouting(): self.__init__(path)
        self.parent_path = parent

    @contextmanager
    def connect(self):
        self._ensure_route()
        persistent = self._session_owner is not None
        if persistent and self._session_active:
            raise RuntimeError('nested connection scopes are not supported in a store session')
        db = self._session_db if persistent else None
        if db is None:
            db = sqlite3.connect(self.path, timeout=120)
            try:
                if Path(self.path).stat().st_size==0:
                    db.execute('PRAGMA auto_vacuum=INCREMENTAL')
                db.execute('PRAGMA journal_mode=WAL')
                db.execute('PRAGMA synchronous=FULL')
                db.execute('PRAGMA foreign_keys=ON')
                db.execute('PRAGMA recursive_triggers=ON')
            except BaseException:
                db.close();raise
            if persistent: self._session_db = db
        if persistent: self._session_active = True
        try:
            with db:
                yield db
        finally:
            if not persistent: db.close()
            else:
                # merge() previously detached by closing the connection.
                try:
                    for _, name, _ in db.execute('PRAGMA database_list').fetchall():
                        if name not in ('main','temp'):
                            db.execute('DETACH DATABASE "'+name.replace('"','""')+'"')
                finally: self._session_active = False

    @contextmanager
    def session(self):
        """Reuse one connection within an exclusive, non-forking work scope.

        Each connect() still commits or rolls back independently with FULL
        synchronization. Only connection setup and implicit close-time WAL
        checkpoints are amortized. Exit closes the connection even on failure.
        """
        self._ensure_route()
        if self._session_depth == 0:
            self._session_owner = (os.getpid(),threading.get_ident())
        self._session_depth += 1
        try: yield self
        finally:
            self._session_depth -= 1
            if self._session_depth == 0:
                try:
                    if self._session_db is not None: self._session_db.close()
                finally:
                    self._session_db = None
                    self._session_owner = None

    def transact(self, assertions, _encoded=None):
        """Assert an unordered set of immutable facts in one logical transaction.

        Transaction identity is the hash of sorted fact addresses. Replaying
        a transaction, importing it in another order, or using another worker
        count creates exactly the same facts. No timestamp participates.
        """
        self._ensure_route()
        facts = {}; objects = {}
        prepared = _encoded if _encoded is not None else [(task,kind,slot,canonical(value)) for task,kind,slot,value in assertions]
        for task, kind, slot, payload in prepared:
            h = hashlib.sha256(payload.encode()).hexdigest()
            address = (task, kind, str(slot))
            if address in facts and facts[address] != h:
                raise ValueError('conflicting facts in transaction')
            facts[address] = h; objects[h] = payload
            if self.parent_path:
                old = self._parent_get(task, kind, slot)
                if old is not None and digest(old) != h:
                    raise ValueError('conflicting parent immutable result')
        record = {'schema':'skein-fact-transaction-v1',
                  'assertions':[[*address,h] for address,h in sorted(facts.items())]}
        tx = digest(record)
        with self.connect() as db:
            db.execute('BEGIN IMMEDIATE')
            for (task,kind,slot), h in sorted(facts.items()):
                old = db.execute('SELECT object_hash FROM skein_bindings WHERE task=? AND kind=? AND slot=?',
                                 (task,kind,slot)).fetchone()
                if old and old[0] != h: raise ValueError('conflicting immutable result: '+str((task,kind,slot)))
            for h,payload in objects.items():
                db.execute('INSERT OR IGNORE INTO skein_objects VALUES (?,?)', (h,payload))
                if db.execute('SELECT payload FROM skein_objects WHERE hash=?',(h,)).fetchone()[0] != payload:
                    raise ValueError('content hash collision')
            for (task,kind,slot),h in sorted(facts.items()):
                db.execute('INSERT OR IGNORE INTO skein_bindings VALUES (?,?,?,?,?)',(task,kind,slot,h,0))
            old = db.execute('SELECT payload FROM skein_transactions WHERE hash=?',(tx,)).fetchone()
            if old and old[0] != canonical(record): raise ValueError('transaction hash collision')
            db.execute('INSERT OR IGNORE INTO skein_transactions VALUES (?,?)',(tx,canonical(record)))
        return tx

    def put(self, task, kind, slot, value):
        payload = canonical(value)
        self.transact([], _encoded=[(task,kind,slot,payload)])
        return hashlib.sha256(payload.encode()).hexdigest()

    @contextmanager
    def batch(self, max_bytes=8*1024*1024):
        """Commit bounded groups; callers publish manifests after their pieces.

        Earlier full groups may survive an exception. Pending facts do not.
        A manifest added last is either in the final atomic transaction or is
        written only after all its referenced groups have committed.
        """
        writer = _FactBatch(self, max_bytes)
        yield writer
        writer.flush()

    def _parent_get(self, task, kind, slot):
        if not self.parent_path or not Path(self.parent_path).exists(): return None
        with closing(sqlite3.connect(Path(self.parent_path).as_uri()+'?mode=ro', uri=True)) as db:
            row = db.execute('SELECT o.hash,o.payload FROM skein_bindings b JOIN skein_objects o '
                             'ON b.object_hash=o.hash WHERE task=? AND kind=? AND slot=?',
                             (task,kind,str(slot))).fetchone()
        if row is None: return None
        value = json.loads(row[1])
        if digest(value) != row[0]: raise ValueError('corrupt parent object')
        return value

    def get(self, task, kind, slot):
        with self.connect() as db:
            row = db.execute('SELECT o.hash,o.payload FROM skein_bindings b '
                             'JOIN skein_objects o ON b.object_hash=o.hash '
                             'WHERE task=? AND kind=? AND slot=?', (task, kind, str(slot))).fetchone()
        if row is None:
            return self._parent_get(task, kind, slot)
        value = json.loads(row[1])
        if digest(value) != row[0]:
            raise ValueError('corrupt stored object')
        return value

    def slots(self, task, kind):
        with self.connect() as db:
            slots = {r[0] for r in db.execute('SELECT slot FROM skein_bindings WHERE task=? AND kind=?', (task,kind))}
        if self.parent_path and Path(self.parent_path).exists():
            with closing(sqlite3.connect(Path(self.parent_path).as_uri()+'?mode=ro',uri=True)) as db:
                slots.update(r[0] for r in db.execute('SELECT slot FROM skein_bindings WHERE task=? AND kind=?',(task,kind)))
        return sorted(slots)

    def event(self, task, kind, **payload):
        with self.connect() as db:
            db.execute('INSERT INTO skein_events(task,kind,payload,created) VALUES (?,?,?,?)',
                       (task, kind, canonical(payload), 0))

    def merge(self, other):
        """Atomic fact-set union. Dependencies and manifests publish together.

        Import diagnostics as content-addressed assertions, excluding wall
        clocks. Repeated imports are idempotent, including their receipt.
        A conflicting fact aborts the whole import; no partial publication.
        """
        other = str(Path(other).resolve())
        if other == str(Path(self.path).resolve()): return
        with self.connect() as db:
            db.execute('ATTACH DATABASE ? AS incoming',(other,))
            db.execute('BEGIN IMMEDIATE')
            conflict = db.execute('SELECT b.task,b.kind,b.slot FROM incoming.skein_bindings b '
                                  'JOIN main.skein_bindings m USING(task,kind,slot) '
                                  'WHERE b.object_hash != m.object_hash LIMIT 1').fetchone()
            if conflict: raise ValueError('conflicting immutable shard binding: '+str(conflict))
            for h,payload in db.execute('SELECT hash,payload FROM incoming.skein_objects'):
                if hashlib.sha256(payload.encode()).hexdigest() != h: raise ValueError('corrupt shard object')
            db.execute('INSERT OR IGNORE INTO main.skein_objects SELECT * FROM incoming.skein_objects')
            db.execute('INSERT OR IGNORE INTO main.skein_bindings '
                       'SELECT task,kind,slot,object_hash,0 FROM incoming.skein_bindings')
            exists = db.execute("SELECT 1 FROM incoming.sqlite_master WHERE name='skein_transactions'").fetchone()
            if exists:
                for h,payload in db.execute('SELECT hash,payload FROM incoming.skein_transactions'):
                    if digest(json.loads(payload)) != h: raise ValueError('corrupt shard transaction')
                db.execute('INSERT OR IGNORE INTO main.skein_transactions SELECT * FROM incoming.skein_transactions')
            # Native events are attempt observations, never mathematical cache
            # identities. Origin+sequence distinguish equal repeated observations.
            for ident,task,kind,payload in list(db.execute('SELECT id,task,kind,payload FROM incoming.skein_events ORDER BY id')):
                event = {'origin_store':other,'origin_id':ident,'task':task,'kind':kind,'payload':json.loads(payload)}
                text = canonical(event); h = digest(event)
                db.execute('INSERT OR IGNORE INTO main.skein_objects VALUES (?,?)',(h,text))
                db.execute('INSERT OR IGNORE INTO main.skein_bindings VALUES (?,?,?,?,?)',
                           ('imported-events','event',h,h,0))
        # Closing the connection commits all assertions at once.
