"""Persistence contract: immutable history, conflicts, concurrency, shard union."""
import concurrent.futures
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
