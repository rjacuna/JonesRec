"""Persistence contract: immutable history, conflicts, concurrency, shard union."""
import concurrent.futures
import multiprocessing
import os
import sqlite3
import tempfile
import unittest
from pathlib import Path
from skein_store import Store


class StoreTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.path = Path(self.temp.name)/'work.sqlite'
        self.store = Store(self.path)

    def test_immutability_and_duplicate_conflict(self):
        a = self.store.put('input', 'result', 0, {'value': 11})
        self.assertEqual(a, self.store.put('input', 'result', 0, {'value': 11}))
        with self.assertRaises(ValueError):
            self.store.put('input', 'result', 0, {'value': 12})
        self.assertEqual(self.store.get('input', 'result', 0), {'value': 11})
        self.store.event('input', 'attempt')
        for table in ('skein_objects', 'skein_bindings', 'skein_events'):
            for command in ('UPDATE %s SET %s=%s' % (table, 'created' if table != 'skein_objects' else 'payload',
                                                     'created' if table != 'skein_objects' else 'payload'),
                            'DELETE FROM '+table):
                with self.assertRaises(sqlite3.DatabaseError):
                    with self.store.connect() as db:
                        db.execute(command)
        # Even a caller with SQLite's default recursive_triggers=OFF cannot
        # rewrite history using INSERT OR REPLACE.
        with sqlite3.connect(self.path) as db:
            for command, args in [
                ('INSERT OR REPLACE INTO skein_objects VALUES (?,?)', (a, '{"value":99}')),
                ('INSERT OR REPLACE INTO skein_bindings VALUES (?,?,?,?,?)',
                 ('input', 'result', '0', 'different-hash', 0)),
                ('INSERT OR REPLACE INTO skein_events VALUES (?,?,?,?,?)',
                 (1, 'input', 'rewritten', '{}', 0))]:
                with self.assertRaises(sqlite3.DatabaseError):
                    db.execute(command, args)

    def test_concurrent_duplicate_writers(self):
        def write(i):
            self.store.put('same', 'block', i % 3, [i % 3])
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            list(pool.map(write, range(24)))
        self.assertEqual(len(self.store.slots('same', 'block')), 3)

    def test_bounded_batch_and_last_manifest(self):
        with self.store.batch(max_bytes=20) as batch:
            for i in range(8): batch.put('batch', 'piece', i, 'x'*12)
            batch.put('batch', 'commit', 0, {'pieces': list(range(8))})
        self.assertEqual(self.store.slots('batch', 'piece'), list(map(str,range(8))))
        self.assertEqual(self.store.get('batch', 'commit', 0)['pieces'], list(range(8)))

    def test_session_commits_before_exit_and_closes_on_failure(self):
        connection = None
        with self.assertRaisesRegex(ValueError, 'stop'):
            with self.store.session():
                self.store.put('s', 'value', 0, 5)
                connection = self.store._session_db
                self.assertEqual(Store(self.path).get('s','value',0),5)
                with self.store.session():
                    self.assertEqual(self.store.get('s','value',0),5)
                    self.assertIs(self.store._session_db,connection)
                raise ValueError('stop')
        with self.assertRaises(sqlite3.ProgrammingError):connection.execute('SELECT 1')
        self.assertEqual(self.store.get('s','value',0),5)

    def test_session_rejects_cross_thread_use_and_repeated_merge_works(self):
        shard=Store(Path(self.temp.name)/'session-shard.sqlite')
        shard.put('shard','value',0,9)
        with self.store.session():
            with concurrent.futures.ThreadPoolExecutor(1) as pool:
                with self.assertRaises(RuntimeError):pool.submit(self.store.get,'s','x',0).result()
            self.store.merge(shard.path);self.store.merge(shard.path)
            self.assertEqual(self.store.get('shard','value',0),9)
            with self.assertRaises(ValueError):self.store.put('shard','value',0,10)
            self.assertEqual(self.store.get('shard','value',0),9)

    def test_killed_writer_preserves_committed_pieces_only(self):
        path=Path(self.temp.name)/'killed.sqlite'
        def write_then_die():
            store=Store(path)
            with store.session(),store.batch(max_bytes=20) as batch:
                batch.put('work','piece',0,'x'*18)
                batch.put('work','piece',1,'pending')
                os._exit(17)
        process=multiprocessing.get_context('fork').Process(target=write_then_die)
        process.start();process.join(10)
        if process.is_alive():process.kill();process.join();self.fail('writer did not exit')
        self.assertEqual(process.exitcode,17)
        store=Store(path)
        self.assertEqual(store.get('work','piece',0),'x'*18)
        self.assertIsNone(store.get('work','piece',1))
        self.assertIsNone(store.get('work','commit',0))

    def test_failed_batch_leaves_no_manifest_or_partial_transaction(self):
        with self.assertRaisesRegex(ValueError, 'stop'):
            with self.store.batch(max_bytes=20) as batch:
                batch.put('batch', 'piece', 0, 'x'*18)
                batch.put('batch', 'piece', 1, 'y')
                raise ValueError('stop')
        self.assertEqual(self.store.get('batch', 'piece', 0), 'x'*18)
        self.assertIsNone(self.store.get('batch', 'piece', 1))
        self.assertIsNone(self.store.get('batch', 'commit', 0))
        with self.assertRaises(ValueError):
            with self.store.batch() as batch:
                batch.put('new', 'piece', 0, 1)
                batch.put('batch', 'piece', 0, 'conflict')
        self.assertIsNone(self.store.get('new', 'piece', 0))

    def test_shard_union_and_event_history(self):
        remote_path = Path(self.temp.name)/'shard.sqlite'
        remote = Store(remote_path)
        remote.put('run', 'block', 1, [1])
        remote.event('run', 'attempt', code='first')
        self.store.put('run', 'block', 0, [0])
        self.store.merge(remote_path)
        self.store.merge(remote_path)
        self.assertEqual(self.store.slots('run', 'block'), ['0', '1'])
        self.assertEqual(len(self.store.slots('imported-events', 'event')), 1)
        remote.put('different', 'block', 0, [8])
        self.store.put('different', 'block', 0, [9])
        with self.assertRaises(ValueError):
            self.store.merge(remote_path)
        self.assertEqual(self.store.get('different', 'block', 0), [9])


if __name__ == '__main__':
    unittest.main()
