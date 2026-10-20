"""Exact compact state transitions, durable checkpoints, and legacy import."""
import copy,gzip,hashlib,json,tempfile,unittest
from pathlib import Path
import compact_boundary as C
import compact_packed as F
import packed_polynomial_burden as K
import prepare_packed as R
import prepare_packed_legacy as L
import prepare_shared as P
from skein_store import Store,digest

class CompactPackedTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root=Path(__file__).resolve().parents[1]
        cls.rows=json.loads(gzip.decompress((root/'research/burden_expanded_52_20261015/final.json.gz').read_bytes()))['records']

    def test_all_5_2_layers_and_inputs_are_unchanged(self):
        for row in self.rows:
            spec=row['selected_spec'];before=copy.deepcopy(spec);frontier=F.initial();states={():{(0,0):(0,1,32,1)}}
            edges=K.B.U.edges_of(spec);done=set()
            for v,plan in zip(spec['order'],F.plans(spec)):
                states,oldstats=K.step(states,v,edges,done);frontier,stats=F.step(frontier,plan);done.add(v)
                actual=F.to_legacy(frontier)
                self.assertEqual({k:K.unpack(p) for k,p in actual.items()},{k:K.unpack(p) for k,p in states.items()})
            self.assertEqual(spec,before)
            with self.assertRaises(TypeError):frontier.states[b'new']=0
            if frontier.polynomials:
                with self.assertRaises(TypeError):frontier.polynomials[0][(0,0)]=None

    def test_winding_encoding_has_no_fixed_range_limit(self):
        boundary=tuple(range(300));key=tuple((i,i+1,10**60,-10**70) for i in range(0,300,2))
        self.assertEqual(C.decode(C.encode(key,boundary),boundary),key)

    def test_reused_source_records_are_validated(self):
        sources=P.source_identity();name,sha=next(iter(sources.items()))
        with tempfile.TemporaryDirectory() as folder:
            store=Store(Path(folder)/'bad-source.sqlite')
            store.put('preparation-sources','python',sha,{'source':'incorrect'})
            with self.assertRaisesRegex(ValueError,'preserved preparation source differs'):
                P.evaluate(self.rows[0]['selected_spec'],store,sources=sources)

    def test_workers_reuse_parent_sources_without_copying_them(self):
        from parallel_backend import parallel,ordered_map
        import sqlite3
        with tempfile.TemporaryDirectory() as folder:
            store=Store(Path(folder)/'shared-sources.sqlite')
            P.evaluate(self.rows[0]['selected_spec'],store)
            def evaluate(index):return P.evaluate(self.rows[index]['selected_spec'],store)[1]['polynomial']
            with parallel(2):values=ordered_map('columns',evaluate,[1,2])
            self.assertEqual(values,[self.rows[i]['polynomial'] for i in [1,2]])
            shards=list(Path(folder).glob('parallel-shards/*/*.sqlite'))
            self.assertEqual(len(shards),2)
            for path in shards:
                db=sqlite3.connect(path)
                try:self.assertEqual(db.execute("SELECT count(*) FROM skein_bindings WHERE task='preparation-sources' AND kind='python'").fetchone()[0],0)
                finally:db.close()

    def test_interruptions_resume_identical_trace_and_result(self):
        spec=max((r['selected_spec'] for r in self.rows),key=lambda s:len(s['order']))
        with tempfile.TemporaryDirectory() as folder:
            interrupted=Store(Path(folder)/'interrupted.sqlite');whole=Store(Path(folder)/'whole.sqlite')
            class Stop(Exception):pass
            def stop(event):
                if event['event']=='checkpoint':raise Stop()
            with self.assertRaises(Stop):P.evaluate(spec,interrupted,checkpoint_interval=5,progress=stop)
            a,ar=P.evaluate(spec,interrupted,checkpoint_interval=5)
            b,br=P.evaluate(spec,whole,checkpoint_interval=500)
            self.assertEqual((a,ar),(b,br))
            self.assertEqual(ar['representation'],F.REPRESENTATION)
            task=ar['task'];latest=max(map(int,interrupted.slots(task,'packed_commit')))
            self.assertEqual(interrupted.slots(task,'packed_commit'),[str(latest)])
            meta=interrupted.get(task,'packed_commit',latest)
            with self.assertRaises(ValueError):F.load(interrupted,task,dict(meta,state_chunks=['bad']))
            with self.assertRaises(ValueError):F.load(interrupted,task,dict(meta,polynomial_chunks=['bad']))
            with self.assertRaises(ValueError):F.load(interrupted,task,dict(meta,states=-1))
            with self.assertRaises(ValueError):F.load(interrupted,task,dict(meta,bins=-1))
            with self.assertRaises(ValueError):interrupted.put(task,'result',0,{})

    def test_legacy_migration_keeps_old_store_and_exact_result(self):
        spec=self.rows[0]['selected_spec']
        with tempfile.TemporaryDirectory() as folder:
            store=Store(Path(folder)/'mixed.sqlite');sources=P.source_identity()
            # Recreate a historical source manifest: the old prepare_packed
            # was byte-for-byte the now retained legacy module.
            old_sources=dict(sources);old_sources['prepare_packed.py']=hashlib.sha256(Path(L.__file__).read_bytes()).hexdigest()
            old_task=L.SCHEMA+'-'+digest({'spec':spec,'sources':old_sources})
            store.put(old_task,'input',0,{'schema':L.SCHEMA,'spec':spec,'sources':old_sources,'kernel':'packed-polynomial-sharing'})
            states={():{(0,0):(0,1,32,1)}};done=set();edges=K.B.U.edges_of(spec);trace=[];work=prep=0;peak=1
            for layer,v in enumerate(spec['order'][:2],1):
                before=L.capacity(states);states,stats=K.step(states,v,edges,done);done.add(v)
                live=before+L.capacity(states);peak=max(peak,live);work+=stats['packed_updates'];prep+=stats['template_updates']
                trace.append(dict(stats,layer=layer,digit_capacity=live))
            metadata={'trace':trace,'peak_digit_capacity':peak,'packed_updates':work,'template_updates':prep,
                      'caps':{'slots':2000000,'updates':75000000}}
            original=L.save(store,old_task,2,states,metadata);old_hash=digest(original)
            poly,result=P.evaluate(spec,store,legacy_task=old_task,checkpoint_interval=2)
            self.assertEqual(K.B.U.encode(poly),self.rows[0]['polynomial'])
            self.assertTrue(result['migration']['exact_round_trip'])
            self.assertEqual(digest(store.get(old_task,'packed_commit',2)),old_hash)
            self.assertEqual(P.evaluate(spec,store,legacy_task=old_task),(poly,result))
            self.assertNotEqual(result['task'],F.task_identity(spec,sources))

    def test_monotone_prefix_remap_preserves_pool_and_polynomials(self):
        spec=self.rows[0]['selected_spec'];frontier=F.initial()
        for plan in F.plans(spec)[:2]:frontier,_=F.step(frontier,plan)
        ports={p:p+400 for p in frontier.boundary};mapped=R.remap(frontier,ports)
        self.assertIs(mapped.polynomials,frontier.polynomials)
        self.assertEqual(F.to_legacy(mapped),R.remap(F.to_legacy(frontier),ports))
        if len(ports)>1:
            old=list(ports);bad=dict(ports);bad[old[0]],bad[old[-1]]=bad[old[-1]],bad[old[0]]
            with self.assertRaises(ValueError):R.remap(frontier,bad)

    def test_rejects_unproved_source_change_during_migration(self):
        spec=self.rows[0]['selected_spec'];sources=P.source_identity();bad=dict(sources)
        bad['graph_bracket.py']='0'*64
        task=L.SCHEMA+'-'+digest({'spec':spec,'sources':bad})
        with tempfile.TemporaryDirectory() as folder:
            store=Store(Path(folder)/'bad.sqlite');store.put(task,'input',0,{'schema':L.SCHEMA,'spec':spec,'sources':bad})
            with self.assertRaises(ValueError):P.evaluate(spec,store,legacy_task=task)

if __name__=='__main__':unittest.main()
