"""Immutable, content-addressed skein work and checkpoints (standard library).

Bindings name mathematical work. Attempts and verification are separate events.
No REPLACE, UPDATE, DELETE, or mutable 'latest checkpoint' pointer is used.
"""
import hashlib
import json
import sqlite3
import time
from contextlib import contextmanager
from pathlib import Path


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True)


def digest(value):
    return hashlib.sha256(canonical(value).encode()).hexdigest()


class Store:
    def __init__(self, path):
        self.path = str(path)
        Path(path).parent.mkdir(parents=True, exist_ok=True)
        with self.connect() as db:
            db.executescript('''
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
            for table in ('skein_objects', 'skein_bindings', 'skein_events'):
                for operation in ('UPDATE', 'DELETE'):
                    db.execute('CREATE TRIGGER IF NOT EXISTS %s_no_%s BEFORE %s ON %s '
                               "BEGIN SELECT RAISE(ABORT,'append-only skein store'); END"
                               % (table, operation.lower(), operation, table))
            # REPLACE can bypass DELETE triggers on connections with recursive
            # triggers disabled. Guard inserts as well, including outside callers.
            db.executescript('''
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

    @contextmanager
    def connect(self):
        db = sqlite3.connect(self.path, timeout=120)
        try:
            db.execute('PRAGMA journal_mode=WAL')
            db.execute('PRAGMA synchronous=FULL')
            db.execute('PRAGMA foreign_keys=ON')
            db.execute('PRAGMA recursive_triggers=ON')
            with db:
                yield db
        finally:
            db.close()

    def put(self, task, kind, slot, value):
        payload = canonical(value)
        h = hashlib.sha256(payload.encode()).hexdigest()
        with self.connect() as db:
            db.execute('BEGIN IMMEDIATE')
            old = db.execute('SELECT object_hash FROM skein_bindings '
                             'WHERE task=? AND kind=? AND slot=?', (task, kind, str(slot))).fetchone()
            if old and old[0] != h:
                raise ValueError('conflicting immutable result: %s/%s/%s' % (task, kind, slot))
            db.execute('INSERT OR IGNORE INTO skein_objects VALUES (?,?)', (h, payload))
            # Compare bytes too: an existing content address must mean the same content.
            if db.execute('SELECT payload FROM skein_objects WHERE hash=?', (h,)).fetchone()[0] != payload:
                raise ValueError('content hash collision')
            db.execute('INSERT OR IGNORE INTO skein_bindings VALUES (?,?,?,?,?)',
                       (task, kind, str(slot), h, time.time()))
        return h

    def get(self, task, kind, slot):
        with self.connect() as db:
            row = db.execute('SELECT o.hash,o.payload FROM skein_bindings b '
                             'JOIN skein_objects o ON b.object_hash=o.hash '
                             'WHERE task=? AND kind=? AND slot=?', (task, kind, str(slot))).fetchone()
        if row is None:
            return None
        value = json.loads(row[1])
        if digest(value) != row[0]:
            raise ValueError('corrupt stored object')
        return value

    def slots(self, task, kind):
        with self.connect() as db:
            return [r[0] for r in db.execute('SELECT slot FROM skein_bindings '
                                            'WHERE task=? AND kind=? ORDER BY slot', (task, kind))]

    def event(self, task, kind, **payload):
        with self.connect() as db:
            db.execute('INSERT INTO skein_events(task,kind,payload,created) VALUES (?,?,?,?)',
                       (task, kind, canonical(payload), time.time()))

    def merge(self, other):
        """Idempotent union, checking conflicting bindings rather than ignoring them."""
        remote = Store(other)
        with remote.connect() as db:
            rows = list(db.execute('SELECT task,kind,slot FROM skein_bindings ORDER BY task,kind,slot'))
        for task, kind, slot in rows:
            self.put(task, kind, slot, remote.get(task, kind, slot))
        with remote.connect() as db:
            events = list(db.execute('SELECT id,task,kind,payload,created FROM skein_events ORDER BY id'))
        for ident, task, kind, payload, created in events:
            event = {'origin_store': str(Path(other).resolve()), 'origin_id': ident,
                     'task': task, 'kind': kind, 'payload': json.loads(payload), 'created': created}
            self.put('imported-events', 'event', digest(event), event)
        self.event('store', 'merge', source=str(other), bindings=len(rows))
