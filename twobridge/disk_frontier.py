"""Exact out-of-core Laurent contraction with atomic, resumable batches.

The mutable SQLite workspace is scratch, separate from the immutable facts
store. Coefficients are decimal TEXT and summed by Python integers, never by
SQLite's fixed-width SUM. A committed cursor and its contributions advance in
the same transaction. Resource settings are deliberately absent from identity.
"""
import contextlib
import fcntl
import json
from pathlib import Path
import sqlite3
import tempfile
import time

from computation_resources import current_resources
from skein_store import canonical, digest
from skein_checkpoints import SCHEMA as CHECKPOINT_SCHEMA, frontier_chunks, latest_frontier, save_frontier_stream

SCHEMA = 'disk-laurent-workspace-v1'


class DiskFrontier:
    def __init__(self, path, identity, chunk_terms=4096, cache_mib=32):
        if any(type(value) is not int or value<1 for value in (chunk_terms,cache_mib)):
            raise ValueError('positive integer chunk and cache limits required')
        self.path = Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.lock = self.path.with_suffix('.lock').open('a')
        try:
            fcntl.flock(self.lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BaseException:
            self.lock.close()
            raise
        try:
            self.db = sqlite3.connect(self.path)
            self.db.execute('PRAGMA journal_mode=WAL')
            self.db.execute('PRAGMA synchronous=FULL')
            self.db.execute('PRAGMA temp_store=FILE')
            self.db.execute('PRAGMA mmap_size=0')
            self.db.execute('PRAGMA cache_size='+str(-int(cache_mib)*1024))
            self.db.create_function('exact_add', 2, lambda a, b: str(int(a)+int(b)))
            self.db.executescript('''
                CREATE TABLE IF NOT EXISTS metadata (key TEXT PRIMARY KEY, value TEXT NOT NULL);
                CREATE TABLE IF NOT EXISTS terms (
                    layer INTEGER, state TEXT, e INTEGER, a INTEGER, b INTEGER, d INTEGER,
                    c TEXT NOT NULL, PRIMARY KEY(layer,state,e,a,b,d)) WITHOUT ROWID;
            ''')
            self.chunk_terms = chunk_terms
            old = self.get('identity')
            if old is not None and old != identity:
                raise ValueError('disk frontier identity mismatch')
            with self.db:
                self.set('identity', identity)
        except BaseException:
            if hasattr(self, 'db'):
                self.db.close()
            self.lock.close()
            raise

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.db.close()
        self.lock.close()

    def get(self, key, default=None):
        row = self.db.execute('SELECT value FROM metadata WHERE key=?', (key,)).fetchone()
        return default if row is None else json.loads(row[0])

    def set(self, key, value):
        self.db.execute('INSERT OR REPLACE INTO metadata VALUES (?,?)', (key, canonical(value)))

    def initialize(self, layer=0, peak=1, fragments=None, expected_states=None):
        if self.get('layer') is not None:
            return
        if fragments is None:
            fragments = [((), [[0, 0, 0, 0, 1]])]
        # A failed import has no completion marker. Clear only this workspace's
        # uncommitted import before retrying; historical facts are never altered.
        with self.db:
            self.db.execute('DELETE FROM terms')
        count = 0
        try:
            for key, rows in fragments:
                state = canonical(key)
                for row in rows:
                    if len(row) != 5 or not row[4]:
                        raise ValueError('invalid frontier term')
                    self.db.execute('INSERT INTO terms VALUES (?,?,?,?,?,?,?)',
                                    (layer, state, *row[:4], str(int(row[4]))))
                    count += 1
                    if count % self.chunk_terms == 0:
                        self.db.commit()
            if expected_states is not None and self.counts(layer)[0] != expected_states:
                raise ValueError('frontier state count mismatch')
            self.set('layer', layer)
            self.set('peak', peak)
            self.set('cursor', None)
            self.db.commit()
        except BaseException:
            self.db.rollback()
            raise

    def batch(self):
        layer = self.get('layer'); cursor = self.get('cursor')
        where = 'layer=?'; args = [layer]
        if cursor is not None:
            where += ' AND (state,e,a,b,d) > (?,?,?,?,?)'; args.extend(cursor)
        return self.db.execute('SELECT state,e,a,b,d,c FROM terms WHERE '+where+
            ' ORDER BY state,e,a,b,d LIMIT ?', (*args, self.chunk_terms)).fetchall()

    def add_batch(self, rows, contributions, prime=None):
        """Atomic exactly-once accumulation, even if cancellation spans batches."""
        layer = self.get('layer')+1
        self.db.create_function('exact_add', 2,
            lambda a,b: str((int(a)+int(b)) % prime if prime else int(a)+int(b)))
        with self.db:
            for state, mon, coefficient in contributions:
                if prime:
                    coefficient %= prime
                if not coefficient:
                    continue
                self.db.execute('''INSERT INTO terms VALUES (?,?,?,?,?,?,?)
                    ON CONFLICT(layer,state,e,a,b,d) DO UPDATE SET c=exact_add(c,excluded.c)''',
                    (layer, state, *mon, str(coefficient)))
                self.db.execute("DELETE FROM terms WHERE layer=? AND state=? AND e=? AND a=? AND b=? AND d=? AND c='0'",
                                (layer,state,*mon))
            self.set('cursor', list(rows[-1][:5]))

    def counts(self, layer=None):
        layer = self.get('layer') if layer is None else layer
        terms = self.db.execute('SELECT count(*) FROM terms WHERE layer=?', (layer,)).fetchone()[0]
        states = self.db.execute('SELECT count(*) FROM (SELECT state FROM terms WHERE layer=? GROUP BY state)',
                                (layer,)).fetchone()[0]
        return states, terms

    def finish_layer(self):
        if self.batch():
            raise ValueError('cannot finish an incompletely consumed frontier')
        layer = self.get('layer')+1
        states, terms = self.counts(layer)
        with self.db:
            self.set('layer', layer)
            self.set('cursor', None)
            self.set('peak', max(self.get('peak'), states))
            self.db.execute('DELETE FROM terms WHERE layer<?', (layer,))
        # Retain database pages for reuse; bound WAL growth after each layer.
        self.db.execute('PRAGMA wal_checkpoint(TRUNCATE)')
        return states, terms

    def fragments(self, terms_per_fragment=4096):
        previous = None; rows = []
        cursor = self.db.execute('SELECT state,e,a,b,d,c FROM terms WHERE layer=? ORDER BY state,e,a,b,d',
                                 (self.get('layer'),))
        for state, e, a, b, d, c in cursor:
            if rows and (state != previous or len(rows) == terms_per_fragment):
                yield json.loads(previous), rows
                rows = []
            previous = state
            rows.append([e,a,b,d,int(c)])
        if rows:
            yield json.loads(previous), rows


def _import_fragments(store, task, manifest, merged):
    count = terms = 0
    if 'schema' in manifest and manifest['schema'] != CHECKPOINT_SCHEMA:
        raise ValueError('unknown Laurent checkpoint schema')
    chunks = frontier_chunks(store, task, manifest) if 'schema' in manifest else [manifest['states']]
    for chunk in chunks:
        count += 1
        for key, rows in chunk:
            if merged and any(row[2] for row in rows):
                raise ValueError('non-quotient checkpoint')
            terms += len(rows)
            yield key, rows
    if terms != manifest.get('term_count', terms) or count != manifest.get('chunk_count', count):
        raise ValueError('frontier manifest count mismatch')


def evaluate_disk(spec, store, task, domain, version, prime=None, max_states=None,
                  checkpoint_every=5, merge_meridians=False, stats_meridians=False):
    import graph_bracket as G
    from u_laurent_engine import edges_of, encode, decode, multiply
    from certification_progress import report
    options = current_resources()
    identity = {'schema': SCHEMA, 'task': task, 'domain': domain}
    with contextlib.ExitStack() as stack:
        if options.frontier_directory:
            directory = Path(options.frontier_directory).expanduser().resolve()
        elif store:
            directory = Path(store.parent_path or store.path).resolve().parent/'disk-frontiers'
        else:
            directory = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix='jonesrec-frontier-')))
        disk = stack.enter_context(DiskFrontier(directory/(digest(identity)+'.sqlite'), identity,
                                               options.frontier_chunk_terms, options.frontier_cache_mib))
        if disk.get('layer') is None:
            start, saved = latest_frontier(store, task) if store else (0, None)
            if saved is not None and (saved['layer'] != start or not 0 <= start <= len(spec['order'])):
                raise ValueError('invalid checkpoint layer')
            disk.initialize(start, saved['peak'] if saved else 1,
                            _import_fragments(store,task,saved,merge_meridians) if saved else None,
                            saved.get('states_count') if saved else None)
        start = disk.get('layer'); order = spec['order']; edges = edges_of(spec)
        if not 0 <= start <= len(order):
            raise ValueError('invalid disk frontier layer')
        done = set(order[:start]); started = time.monotonic()
        report('kernel_started', task=task, resumed_layer=start, total_layers=len(order),
               states=disk.counts()[0], backend=version, frontier_storage='disk',
               workspace=str(disk.path), chunk_terms=options.frontier_chunk_terms,
               resumed_partial_layer=disk.get('cursor') is not None)
        def quotient(poly):
            out = {}
            for (e,a,b,d),c in poly.items():
                mon = (e,a+b,0,d) if merge_meridians else (e,a,b,d)
                out[mon] = out.get(mon,0)+c
            return {m:c for m,c in out.items() if c}
        def checkpoint(layer, states, terms, guarded=False):
            if store:
                save_frontier_stream(store, task, layer, disk.get('peak'), states,
                                     disk.fragments(), kind='laurent_disk_frontier')
            report('kernel_checkpoint', task=task, layer=layer, total_layers=len(order),
                   states=states, terms=terms, guarded=guarded, frontier_storage='disk')
        for index in range(start, len(order)):
            v = order[index]
            while True:
                rows = disk.batch()
                if not rows:
                    break
                def contributions():
                    # Only one connectivity state's transitions are cached at a
                    # time; neither state count nor polynomial length sets RAM.
                    previous = None; transitions = []
                    for state,e,a,b,d,c in rows:
                        if state != previous:
                            key = tuple(tuple(edge) for edge in json.loads(state))
                            transitions = []
                            for exponent,pairs in ((-1,((0,1),(2,3))),(1,((0,3),(1,2)))):
                                target,loops = G.step_match(key,v,pairs,edges,done)
                                transitions.append((canonical(target),exponent,quotient(G.factor_loops(loops).d)))
                            previous = state
                        for target,exponent,factor in transitions:
                            for (ee,aa,bb,dd),cc in factor.items():
                                yield target,(e+ee+exponent,a+aa,b+bb,d+dd),int(c)*cc
                disk.add_batch(rows, contributions(), prime)
                del rows
            states, terms = disk.finish_layer(); done.add(v)
            guarded = max_states is not None and states > max_states
            if (index+1) % checkpoint_every == 0 or index+1 == len(order) or guarded:
                checkpoint(index+1, states, terms, guarded)
            if guarded:
                raise RuntimeError('Laurent state guard; disk frontier saved')
        answer = {}
        for key, rows in disk.fragments(options.frontier_chunk_terms):
            if key:
                raise ValueError('unclosed disk frontier')
            answer.update({tuple(row[:4]):row[4] for row in rows})
        # Public consumers currently require an in-memory final polynomial.
        # The process-tree watchdog remains active through this and Sage work.
        answer = multiply(multiply(answer,quotient(decode(spec['factor'])),prime),
                          quotient(G.factor_loops(spec['loops']).d),prime)
        stats = {'peak_states':disk.get('peak'),'final_terms':len(answer),'layers':len(order),
                 'symbolic_A':True,'prime':prime,'version':version}
        if stats_meridians:
            stats['merge_meridians'] = merge_meridians
        if store:
            store.put(task,'result',0,{'polynomial':encode(answer),'stats':stats})
        report('kernel_completed',task=task,frontier_storage='disk',
               elapsed_seconds=time.monotonic()-started,**stats)
        return answer,stats
