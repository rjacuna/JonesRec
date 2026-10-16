"""Timestamp-free fact transactions, shard isolation and process barriers."""
import sqlite3
import os
import gc
import tempfile
import unittest
import weakref
from concurrent.futures import Future
from pathlib import Path
from parallel_backend import parallel, ordered_map, ProcessMap, code_fingerprint
from skein_store import Store

class ParallelTests(unittest.TestCase):
    def test_diagram_schedule_uses_estimates_then_core_power(self):
        from parallel_backend import diagram_schedule
        jobs=[('U',0),('U',1),('U',2)]
        self.assertEqual(diagram_schedule(jobs),jobs[::-1])
        self.assertEqual(diagram_schedule(jobs,{('U',0):100,('U',1):30,('U',2):50}),[jobs[0],jobs[2],jobs[1]])
        self.assertEqual(jobs,[('U',0),('U',1),('U',2)])

    def test_fixed_dispatcher_reuses_pool_across_phases(self):
        from unittest.mock import patch
        import parallel_backend
        original=parallel_backend.futures.ProcessPoolExecutor;sizes=[]
        def executor(*args,**kwargs):
            sizes.append(kwargs['max_workers']);return original(*args,**kwargs)
        def work(item):return item,os.getpid()
        with patch('parallel_backend.futures.ProcessPoolExecutor',executor),parallel(2):
            with ProcessMap('columns',work) as pool:
                results=[]
                for phase in ('columns','slides','columns'):
                    values=ordered_map(phase,work,range(4),key=phase,pool=pool)
                    self.assertEqual([v[0] for v in values],list(range(4)))
                    results.extend(values)
                with self.assertRaises(ValueError):ordered_map('columns',lambda x:x,[1],pool=pool)
        self.assertEqual(sizes,[2]);self.assertLessEqual(len({p for _,p in results}),2)

    def test_spills_use_configured_data_volume(self):
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as root,patch.dict(os.environ,{'JONESREC_IPC_DIRECTORY':root}):
            with parallel(2,inline_result_bytes=32),ProcessMap('columns',lambda _:b'x'*1000) as mapper:
                self.assertEqual(Path(mapper.transport_directory.name).parent,Path(root))
                self.assertEqual(mapper.map([1,2]),[b'x'*1000]*2)
            self.assertEqual(list(Path(root).iterdir()),[])

    def test_byte_admission_and_spilled_results(self):
        with parallel(8,pending_bytes=250,inline_result_bytes=128):
            with ProcessMap('columns',lambda item:item*100,max_workers=2) as mapper:
                out=mapper.map([b'x'*200 for _ in range(4)])
                directory=mapper.transport_directory.name
                self.assertEqual(out,[b'x'*20000]*4)
                self.assertLessEqual(mapper.peak_pending_bytes,250)
                self.assertEqual(mapper.spilled_results,4)
                self.assertEqual(list(Path(directory).iterdir()),[])
            self.assertFalse(Path(directory).exists())

    def test_memory_admission_and_oversize_rejection(self):
        with parallel(4):
            with ProcessMap('columns',lambda item:item,memory_budget_bytes=10,
                            memory_estimate=lambda item:6) as mapper:
                self.assertEqual(mapper.map(range(5)),list(range(5)))
                self.assertLessEqual(mapper.peak_reserved_memory,10)
            with ProcessMap('columns',lambda item:item,memory_budget_bytes=10,
                            memory_estimate=lambda item:11) as mapper:
                with self.assertRaises(ValueError):mapper.map([1])

    def test_spill_corruption_rejected_before_unpickle(self):
        from parallel_transport import spill,restore
        with tempfile.TemporaryDirectory() as directory:
            ref=spill({'x':'data'*1000},directory,32)
            Path(ref.path).write_bytes(b'corrupt')
            with self.assertRaises(ValueError):restore(ref,directory)
            self.assertFalse(Path(ref.path).exists())

    def test_pool_is_limited_to_available_work(self):
        from unittest.mock import patch
        original=__import__('concurrent.futures',fromlist=['ProcessPoolExecutor']).ProcessPoolExecutor
        sizes=[]
        def executor(*args,**kwargs):
            sizes.append(kwargs['max_workers']);return original(*args,**kwargs)
        with patch('parallel_backend.futures.ProcessPoolExecutor',executor):
            with parallel(16):self.assertEqual(ordered_map('columns',lambda i:i*i,[2,3]),[4,9])
        self.assertEqual(sizes,[2])

    def test_code_identity_ignores_only_snapshot_path(self):
        def compiled(path, value):
            scope = {}
            exec(compile('def work(x):\n    return (lambda: x+'+str(value)+')()\n', path, 'exec'), scope)
            return scope['work'].__code__
        first = code_fingerprint(compiled('/attempt/0/entry.py', 1))
        self.assertEqual(first, code_fingerprint(compiled('/attempt/1/entry.py', 1)))
        self.assertNotEqual(first, code_fingerprint(compiled('/attempt/1/entry.py', 2)))

    def test_snapshot_restart_reuses_unmerged_checkpoint(self):
        # A hard worker exit leaves committed checkpoints only in its shard.
        # The supervisor's next attempt compiles identical code at a new path.
        source = '''
def job(i):
    increment = lambda v: v+1
    checkpoint = store.get('interrupted', 'checkpoint', i)
    if checkpoint is None:
        store.put('interrupted', 'checkpoint', i, increment(i))
    if crash and i == 0:
        os._exit(19)
    return checkpoint is not None
'''
        with tempfile.TemporaryDirectory() as d:
            store = Store(Path(d)/'resume.sqlite')
            def compile_job(attempt, crash):
                scope = {'store': store, 'os': os, 'crash': crash}
                exec(compile(source, str(Path(d)/str(attempt)/'entry.py'), 'exec'), scope)
                return scope['job']
            with parallel(2), self.assertRaises(RuntimeError):
                ordered_map('columns', compile_job(0, True), [0, 1], key='restart')
            self.assertIsNone(store.get('interrupted', 'checkpoint', 0))
            self.assertTrue(any(Store(p).get('interrupted', 'checkpoint', 0) == 1
                                for p in Path(d).glob('parallel-shards/*/*.sqlite')))
            with parallel(2):
                resumed = ordered_map('columns', compile_job(1, False), [0, 1], key='restart')
            self.assertTrue(resumed[0], 'new snapshot lost the previous worker shard')
            self.assertEqual(store.get('interrupted', 'checkpoint', 0), 1)

    def test_consumed_results_released_before_refill(self):
        class Payload(dict):
            pass
        references = []
        class ImmediatePool:
            def submit(pool, function, work):
                if len(references) == 4:
                    gc.collect()
                    self.assertTrue(all(ref() is None for ref in references),
                                    'consumed results retained while refilling the pool')
                index, job, item = work
                payload = Payload(value=item)
                references.append(weakref.ref(payload))
                future = Future()
                future.set_result((index, True, payload, {}))
                return future
        mapper = ProcessMap('columns', lambda value: value)
        mapper.pool = ImmediatePool()
        seen = []
        with parallel(2):
            for index, payload in mapper.results(range(8)):
                seen.append((index, payload['value']))
                del payload
        self.assertEqual(sorted(seen), [(i, i) for i in range(8)])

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
