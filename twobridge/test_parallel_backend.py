"""Timestamp-free fact transactions, shard isolation and process barriers."""
import sqlite3
import os
import tempfile
import unittest
from pathlib import Path
from parallel_backend import parallel, ordered_map
from skein_store import Store

class ParallelTests(unittest.TestCase):
    def test_transactions(self):
        with tempfile.TemporaryDirectory() as d:
            s=Store(Path(d)/'a.sqlite')
            facts=[('t','x',0,[1]),('t','x',1,[2])]
            self.assertEqual(s.transact(facts),s.transact(list(reversed(facts))))
            with self.assertRaises(ValueError): s.transact([('new','x',0,1),('t','x',0,3)])
            self.assertIsNone(s.get('new','x',0))
            with s.connect() as db:
                self.assertEqual(db.execute('SELECT COUNT(*) FROM skein_transactions').fetchone()[0],1)
                self.assertEqual(db.execute('SELECT SUM(created) FROM skein_bindings').fetchone()[0],0)
    def test_atomic_merge(self):
        with tempfile.TemporaryDirectory() as d:
            a,b=Store(Path(d)/'a.sqlite'),Store(Path(d)/'b.sqlite')
            a.put('z','result',0,1);b.put('a','result',0,2);b.put('z','result',0,3)
            with self.assertRaises(ValueError): a.merge(b.path)
            self.assertIsNone(a.get('a','result',0))
    def test_private_stores_and_resume(self):
        with tempfile.TemporaryDirectory() as d:
            store=Store(Path(d)/'a.sqlite');store.put('input','x',0,7)
            def job(i):
                self.assertEqual(store.get('input','x',0),7)
                store.put('work','value',i,i*i)
                return i*i
            with parallel(2):
                self.assertEqual(ordered_map('columns',job,range(8)),[i*i for i in range(8)])
                self.assertEqual(ordered_map('columns',job,range(8)),[i*i for i in range(8)])
            self.assertEqual(len(store.slots('work','value')),8)
            self.assertTrue(list(Path(d).glob('parallel-shards/*/*.sqlite')))
    def test_failed_work_retains_checkpoints(self):
        with tempfile.TemporaryDirectory() as d:
            store=Store(Path(d)/'a.sqlite')
            def job(i):
                store.put('job','checkpoint',i,i)
                if i==1: raise ValueError('intentional failure')
                return i
            with parallel(2), self.assertRaises(RuntimeError): ordered_map('columns',job,[0,1])
            self.assertEqual(store.slots('job','checkpoint'),['0','1'])

    def test_nested_maps_and_database_override(self):
        from parallel_backend import database
        with tempfile.TemporaryDirectory() as d:
            source=Path(d)/'source.sqlite';target=Path(d)/'target.sqlite'
            with database(target,default=source):
                parent=Store(source);parent.put('input','x',0,9)
                def job(i):
                    # Repeated outer worker calls survive nested local maps.
                    with parallel(8):
                        values=ordered_map('frontier',lambda j:j*j,[i,i+1])
                    Store(source).put('nested','value',i,values)
                    return values
                with parallel(2):out=ordered_map('columns',job,range(6))
            self.assertFalse(source.exists())
            self.assertEqual(len(Store(target).slots('nested','value')),6)
            self.assertEqual(out,[[i*i,(i+1)**2] for i in range(6)])
    def test_worker_death_fails_without_hanging(self):
        def die(i):
            if i==0:os._exit(19)
            return i
        with parallel(2),self.assertRaises(Exception):ordered_map('columns',die,[0,1])

    def test_imported_and_live_progress(self):
        from certification_progress import attempt,report,status
        with tempfile.TemporaryDirectory() as d:
            store=Store(Path(d)/'a.sqlite')
            with attempt(store) as run:
                def job(i):report('worker_test',index=i);return i
                with parallel(2):ordered_map('columns',job,[0,1])
                events=status(store.path,run)
                self.assertEqual(len([e for e in events if e['event']=='worker_test']),2)
                shards=list(Path(d).glob('parallel-shards/*/*.sqlite'))
                for shard in shards:store.merge(shard)
                self.assertEqual(len([e for e in status(store.path,run) if e['event']=='worker_test']),2)

    def test_reused_process_routes_each_job(self):
        from parallel_backend import ProcessMap
        with tempfile.TemporaryDirectory() as d:
            store=Store(Path(d)/'a.sqlite')
            def job(i):store.put('reused','value',i,i);return i
            with parallel(2),ProcessMap('columns',job) as mapper:
                for i in range(12):
                    self.assertEqual(mapper.map([i]),[i])
                    self.assertEqual(Store(store.path).get('reused','value',i),i)
            self.assertEqual(len(list(Path(d).glob('parallel-shards/*/*.sqlite'))),12)

    def test_progress_filters_unrelated_database_shards(self):
        from certification_progress import attempt,report,status
        with tempfile.TemporaryDirectory() as d:
            a,b=Store(Path(d)/'a.sqlite'),Store(Path(d)/'b.sqlite')
            with attempt(b) as foreign:
                with parallel(2):ordered_map('columns',lambda i:report('foreign_event',index=i),[0,1])
            self.assertFalse(status(a.path))
            self.assertTrue(status(b.path,foreign))

if __name__=='__main__':unittest.main()
