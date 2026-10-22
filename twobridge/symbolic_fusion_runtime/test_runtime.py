import unittest,tempfile,json,gzip,sys
from pathlib import Path
from unittest.mock import patch
import generic as G
from generic import F,P,L,aa,bb
import checkpoints as C
from legacy import parse_fraction
from resources import peak_bytes,pressure
from kernels import EventPool,cleared_sum,ordinary_sum

class RuntimeTests(unittest.TestCase):
    def setUp(self):C.STOP=False;C.REQUEST=False
    def test_shared_fusion_indices_across_backends(self):
        import kernels,native_transport,resident,run as R
        from types import SimpleNamespace
        colors,states=G.serial_step((aa,aa),{(bb+bb,):F(1)},['cup',1])
        expected={}
        # Fuse the two inserted fundamental strands in the native local context.
        for (old,terminal,root),value in states.items():
            for channel in G.intersect(G.label(1),G.label(1),aa,terminal):
                key=(channel,terminal,root)
                term=value*G.recouple(aa,G.label(1),old,G.label(1),terminal,channel)
                expected[key]=expected.get(key,F(0))+term
        expected={s:c for s,c in expected.items() if c}
        self.assertEqual(resident.fuse_local(colors,states,1,2),expected)
        group={s[:1]:c for s,c in states.items()}
        suffix=next(iter(states))[1:]
        rows=[([list(v) for v in s],C.encode_fraction(c)) for s,c in group.items()]
        _,result,_=kernels._recouple_task((0,[],[list(v) for v in suffix],rows,
                                         [list(c) for c in colors],1,2))
        self.assertEqual({tuple(L(*v) for v in s):C.decode_fraction(c) for s,c in result},expected)
        _,result,_=native_transport.recouple_task((0,[],[tuple(v) for v in suffix],
            [(tuple(tuple(v) for v in s),c) for s,c in group.items()],
            [tuple(c) for c in colors],1,2))
        self.assertEqual({tuple(L(*v) for v in s):c for s,c in result},expected)
        with patch.multiple(R,STORE=SimpleNamespace(last={},load=lambda key:None),
                            POOL=SimpleNamespace(workers=1),PEAK=0,
                            emit=lambda **kw:None,boundary=lambda *args:None):
            self.assertEqual(R.fuse('test',colors,states,1,2,'left'),expected)

    def test_malformed_tuples_rejected_in_runtime_paths(self):
        from kernels import transitions
        from run import fused_norm,block_channel
        for state in ((),(bb,bb)):
            with self.assertRaises(ValueError):G.serial_step((aa,aa),{state:F(1)},['crossing',1,1])
            with self.assertRaises(ValueError):list(transitions((aa,aa),state,['crossing',1,1]))
            with self.assertRaises(ValueError):block_channel((aa,aa),state,1,1)
            with self.assertRaises(ValueError):fused_norm((aa,aa),state,1,1)
    def test_block_channel_singleton_and_fused(self):
        from run import block_channel
        colors=(L(0,0,1),L(0,0,2),L(0,0,3),L(0,0,4))
        state=(L(0,0,8),L(0,0,9),L(0,0,10))
        self.assertEqual(block_channel(colors,state,1,1),colors[1])
        self.assertEqual(block_channel(colors,state,2,1),colors[2])
        self.assertEqual(block_channel(colors,state,1,2),state[0])
        self.assertEqual(block_channel(colors,state,1,3),state[1])
        with self.assertRaises(ValueError):block_channel(colors,state,1,0)

    def test_empty_boundary_cup_and_reopening(self):
        from kernels import transitions
        self.assertEqual(list(transitions((),(),['cup',0])),[((G.ZERO,),F(1))])
        one=G.label(1)
        colors,states=G.serial_step((),{():F(1)},['cup',0])
        self.assertEqual(colors,(one,one))
        self.assertEqual(states,{(G.ZERO,):F(1)})
        colors,states=G.serial_step(colors,states,['cap',0])
        self.assertEqual(colors,())
        self.assertEqual(states,{():G.delta(one).value()})
        colors,states=G.serial_step(colors,states,['cup',0])
        self.assertEqual(colors,(one,one))
        self.assertEqual(states,{(G.ZERO,):G.delta(one).value()})

    def test_portable_memory(self):
        self.assertEqual(peak_bytes(123,'linux'),125952)
        self.assertEqual(peak_bytes(123,'darwin'),123)
        self.assertFalse(pressure({'available_bytes':10**10,'process_tree_rss_bytes':10**8,'peak_rss_bytes':10**20},2**30))
    def test_codec_integrity_latest_lock_and_interner(self):
        with tempfile.TemporaryDirectory() as tmp:
            s=C.Store(tmp,{'test':1},chunk_rows=2)
            with self.assertRaises(RuntimeError):C.Store(tmp,{'test':1})
            A,u,v=map(F,P.gens());q=(A+u)/(v+A)
            obj={'colors':[[1,0,0]],'index':1,'complete':True,'peak_states':2,'states':{(L(0,0,1),):q,(L(0,0,2),):q}}
            h=s.save('U-left',obj);loaded=s.load('U-left')
            self.assertEqual(loaded['states'],obj['states'])
            self.assertIs(loaded['states'][(L(0,0,1),)],loaded['states'][(L(0,0,2),)])
            old=h['chunks'][0]['file'];obj['index']=2;obj['states']={(L(0,0,3),):q+1};h=s.save('U-left',obj)
            self.assertFalse((Path(tmp)/old).exists())
            path=Path(tmp)/h['chunks'][0]['file'];path.write_bytes(path.read_bytes()+b'x')
            with self.assertRaises(ValueError):s.load('U-left')
            s.close()
    def test_manifest_last_fault(self):
        with tempfile.TemporaryDirectory() as tmp:
            s=C.Store(tmp,{});base={'index':1,'states':{(L(0,0,1),):F(2)}};s.save('a',base)
            atomic=C.atomic
            def fault(path,data):
                if str(path).endswith('.head.json'):raise OSError('simulated interrupted publication')
                return atomic(path,data)
            with patch.object(C,'atomic',fault):
                with self.assertRaises(OSError):s.save('a',{'index':2,'states':{(L(0,0,1),):F(3)}})
            self.assertEqual(s.load('a')['states'],base['states']);s.close()
    def test_result_reuse(self):
        with tempfile.TemporaryDirectory() as tmp:
            r=C.Results(tmp,'source');r.save('x.json',[[1]],{'parent':'a'})
            self.assertEqual(r.load('x.json',{'parent':'a'}),[[1]])
            (Path(tmp)/'orphan.json').write_bytes(C.canonical([1]))
            r.save('orphan.json',[1]);self.assertEqual(r.load('orphan.json'),[1])
            with self.assertRaises(ValueError):r.load('x.json',{'parent':'b'})
            (Path(tmp)/'x.json').write_text('[[2]]')
            with self.assertRaises(ValueError):r.load('x.json',{'parent':'a'})
    def test_legacy_parser(self):
        for text in ['(A^2 + 3/2*u*v - 1)/(A*u + 2*v^3)','-A^2','3/2','0','(u^2-1)/(v^2-1)']:
            self.assertEqual(parse_fraction(text),F(text))
        with self.assertRaises(ValueError):parse_fraction('__import__("os")')
        with self.assertRaises(ValueError):parse_fraction('A/0')
    def test_denominator_clearing_and_cancellation(self):
        A,u,v=map(F,P.gens());items=[(1/(A+u),v/(A-u)),(-1/(A+u),v/(A-u)),(A,u/v)]
        self.assertEqual(cleared_sum(items),ordinary_sum(items))
    def test_manifest_metadata_corruption(self):
        with tempfile.TemporaryDirectory() as tmp:
            s=C.Store(tmp,{});s.save('a',{'index':1,'states':{(L(),):F(1)}})
            path=Path(tmp)/'a.head.json';head=json.loads(path.read_text());head['meta']['index']=2;path.write_bytes(C.canonical(head))
            with self.assertRaises(ValueError):s.load('a')
            s.close()
    def test_wrong_legacy_design_rejected(self):
        import hashlib
        from legacy import import_phase
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);old=root/'old';old.mkdir();(old/'checkpoints').mkdir()
            design={'rank':4,'designs':{'U':{'diagram':1}}};data=C.canonical(design);(old/'design.json').write_bytes(data)
            (old/'checkpoints/identity.json').write_bytes(C.canonical({'source_sha256':{},'design_sha256':hashlib.sha256(data).hexdigest()}))
            new=root/'design.json';new.write_bytes(C.canonical({'rank':4,'designs':{'U':{'diagram':2}}}))
            store=C.Store(root/'new',{'inputs':{str(new):hashlib.sha256(new.read_bytes()).hexdigest()}})
            with self.assertRaises(ValueError):import_phase(old,'U-left',store)
            store.close()
    def test_invalid_partition_mode_rejected(self):
        with self.assertRaises(ValueError):EventPool(2,mode='cleared',partition='source')

    def test_worker_failure_stops_siblings(self):
        import time,multiprocessing
        from concurrent.futures import ProcessPoolExecutor
        pool=EventPool(2);pool.pool=ProcessPoolExecutor(2,mp_context=multiprocessing.get_context('spawn'))
        failure=pool.pool.submit(int,'invalid');pool.pool.submit(time.sleep,1)
        started=time.monotonic()
        try:
            with self.assertRaises(ValueError):pool.wait_future(failure)
            self.assertTrue(C.STOP)
        finally:pool.close()
        self.assertLess(time.monotonic()-started,12)

    def test_native_recoupling_respects_headroom(self):
        import native_transport as N
        pool=EventPool(4,transport='native',reserve_bytes=100)
        with patch.object(N,'memory_snapshot',return_value={'available_bytes':150}), patch.object(N,'evaluate',side_effect=AssertionError('unsafe dispatch')), patch.object(N,'recouple_task',return_value=(0,[],0)):
            self.assertEqual(list(N.fuse_groups(pool,[],[(((),()),{})],0,0)),[(0,{},0)])

    def test_waiting_worker_pressure_requests_safe_stop(self):
        from concurrent.futures import Future
        import kernels
        pool=EventPool(2,reserve_bytes=100);future=Future();future.set_exception(SystemExit(75))
        with patch.object(kernels,'memory_snapshot',return_value={'available_bytes':50}):
            with self.assertRaises(SystemExit):pool.wait_future(future)
        self.assertTrue(C.STOP);self.assertTrue(C.REQUEST)

    def test_recoupling_stop_saves_completed_groups(self):
        import run as R,time
        from types import SimpleNamespace
        states={(L(0,0,1),L(0,0,2),L(0,0,3)):F(1),(L(0,0,1),L(0,0,2),L(0,0,4)):F(1)}
        first={next(iter(states)):F(1)}
        def interrupted(*args):
            yield 0,first,1
            raise SystemExit(75)
        with tempfile.TemporaryDirectory() as tmp:
            R.STORE=C.Store(tmp,{});R.POOL=SimpleNamespace(workers=2,threshold=1,fuse_groups=interrupted);R.START=time.monotonic();R.PEAK=0;R.RESERVE=1;R.CEILING=None;R.INTERVAL=480
            try:
                with self.assertRaises(SystemExit):R.fuse('U',(aa,)*4,states,1,2,'left')
                saved=R.STORE.load('U-left-fused')
                self.assertEqual(saved['index'],1);self.assertFalse(saved['complete']);self.assertEqual(saved['states'],first)
            finally:R.STORE.close()

    def test_stop_does_not_duplicate_committed_checkpoint(self):
        import run as R,time
        from types import SimpleNamespace
        states={(L(0,0,1),L(0,0,2),L(0,0,3)):F(1),(L(0,0,1),L(0,0,2),L(0,0,4)):F(1)}
        first={next(iter(states)):F(1)}
        def stop_after_group(*args):
            C.STOP=True
            yield 0,first,1
        with tempfile.TemporaryDirectory() as tmp:
            R.STORE=C.Store(tmp,{});R.POOL=SimpleNamespace(workers=2,threshold=1,fuse_groups=stop_after_group);R.START=time.monotonic();R.PEAK=0;R.RESERVE=1;R.CEILING=None;R.INTERVAL=480
            try:
                with patch.object(R.STORE,'save',wraps=R.STORE.save) as save:
                    with self.assertRaises(SystemExit):R.fuse('U',(aa,)*4,states,1,2,'left')
                    self.assertEqual(save.call_count,1)
                self.assertEqual(R.STORE.load('U-left-fused')['index'],1)
            finally:R.STORE.close();C.STOP=False

    def test_prefix_capture_is_exact(self):
        import run as R,time
        from prefixes import plan
        cup=['cup',1];cap=['cap',1];loop=['block_loop',1,2]
        design={'designs':{'U':{'diagram':{'instructions':[cup,cap,loop]}},'V':{'diagram':{'instructions':[cup,loop]}}}}
        with tempfile.TemporaryDirectory() as tmp:
            R.STORE=C.Store(tmp,{});R.POOL=EventPool(1);R.START=time.monotonic();R.PEAK=0;R.RESERVE=1;R.CEILING=None;R.INTERVAL=480;R.REUSE_PLAN=plan(design)
            try:
                R.contract('U',[cup,cap],'left');got=R.STORE.load('V-left')
                colors,states=G.serial_step((aa,aa),{(bb+bb,):F(1)},cup)
                self.assertEqual(got['states'],states);self.assertEqual(tuple(map(tuple,got['colors'])),colors);self.assertTrue(got['complete'])
            finally:R.REUSE_PLAN={};R.STORE.close();R.POOL.close()
    def test_completed_weights_skip_halves(self):
        import run as R,time
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);R.STORE=C.Store(root/'cp',{});R.OUT=root/'results';R.RESULTS=C.Results(R.OUT,R.STORE.identity);R.START=time.monotonic();R.PEAK=0
            R.STORE.save('U-weights',{'weights':{L():F(1)},'index':1,'complete':True})
            try:
                with patch.object(R,'contract',side_effect=AssertionError('must not restore halves')):
                    self.assertEqual(R.compute('U',{'framing':0,'maximum_power':0}),[{(0,0,0,0):1}])
            finally:R.STORE.close()

    def test_safe_boundary_stop_and_resume(self):
        import run as R
        from kernels import EventPool
        import time
        with tempfile.TemporaryDirectory() as tmp:
            R.STORE=C.Store(tmp,{'test':'resume'});R.POOL=EventPool(1)
            R.START=time.monotonic();R.PEAK=0;R.RESERVE=1;R.CEILING=None;R.INTERVAL=480
            events=[('cup',1),('cap',1)]
            C.STOP=True
            with self.assertRaises(SystemExit):R.contract('U',events,'left')
            partial=R.STORE.load('U-left');self.assertEqual(partial['index'],1);self.assertFalse(partial['complete'])
            C.STOP=False;actual=R.contract('U',events,'left')
            expected=G.serial_step((aa,aa),{(bb+bb,):F(1)},events[0]);expected=G.serial_step(*expected,events[1])
            self.assertEqual(actual,expected);self.assertTrue(R.STORE.load('U-left')['complete'])
            R.STORE.close();R.POOL.close()
    def test_cached_chunks_survive_and_reject_corruption(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache=C.Results(tmp,'kernel')
            pool=EventPool(2,threshold=1,cache=cache)
            try:
                colors=(aa,aa);states={(bb+bb,):F(1)};event=('cup',1)
                first=pool.step(colors,states,event);second=pool.step(colors,states,event)
                self.assertEqual(first,second);self.assertGreater(pool.cache_hits,0)
                path=next(p for p in Path(tmp).glob('*.json') if not p.name.endswith('.receipt.json'))
                path.write_text('[]')
                with self.assertRaises(ValueError):pool.step(colors,states,event)
            finally:pool.close()

    def test_native_pipe_forward_reverse(self):
        events=[('cup',1),('crossing',2,1),('crossing',2,-1),('cap',1)]
        for partition in ('source','destination'):
            pool=EventPool(2,threshold=1,partition=partition,transport='native')
            try:
                for reverse in (False,True):
                    colors=(aa,aa);states={(bb+bb,):F(1)}
                    for event in reversed(events) if reverse else events:
                        expected=G.serial_step(colors,states,event,reverse)
                        self.assertEqual(pool.step(colors,states,event,reverse),expected)
                        colors,states=expected
            finally:pool.close()

    def test_event_kernels_forward_reverse(self):
        # Actual small symbolic tangle with cup/crossing/cap; compare every step.
        events=[('cup',1),('crossing',2,1),('crossing',2,-1),('cap',1)]
        for reverse in (False,True):
            sequence=list(reversed(events)) if reverse else events
            colors=(aa,aa);states={(bb+bb,):F(1)}
            with_pool=EventPool(2,threshold=1)
            cleared=EventPool(1,threshold=1,mode='cleared')
            try:
                for event in sequence:
                    expected=G.serial_step(colors,states,event,reverse)
                    self.assertEqual(with_pool.step(colors,states,event,reverse),expected)
                    self.assertEqual(cleared.step(colors,states,event,reverse),expected)
                    colors,states=expected
            finally:with_pool.close();cleared.close()

if __name__=='__main__':unittest.main()
