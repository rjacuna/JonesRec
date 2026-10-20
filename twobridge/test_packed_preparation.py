"""Exact packing, widening, cancellation, and interrupted checkpoint recovery."""
import copy,gzip,json,random,tempfile,unittest
from pathlib import Path
import packed_polynomial_burden as K
import prepare_shared as P
import prepare_packed as R
from skein_store import Store,digest

class PackedPreparation(unittest.TestCase):
    def test_widening_and_signed_cancellation(self):
        rng=random.Random(811);packed={};expected={}
        for i in range(250):
            a=2*rng.randrange(-30,31);x=rng.randrange(4);y=rng.randrange(3)
            c=rng.choice([-1,1])*(1<<rng.randrange(190))+rng.randrange(-100,100)
            shift=(a,x,0,y)
            K.add_shift(packed,{(0,0):(0,1,32,1)},shift,c)
            mon=(a,x,0,y);expected[mon]=expected.get(mon,0)+c
        self.assertEqual(K.unpack(packed),{m:c for m,c in expected.items() if c})
        for (a,x,z,y),c in list(expected.items()):K.add_shift(packed,{(0,0):(0,1,32,1)},(a,x,0,y),-c)
        self.assertEqual(packed,{})

    def test_twenty_reference_polynomials(self):
        path=Path(__file__).resolve().parents[1]/'research/burden_expanded_52_20261015/final.json.gz'
        for row in json.loads(gzip.decompress(path.read_bytes()))['records']:
            spec=copy.deepcopy(row['selected_spec']);poly,stats=K.audit(spec)
            self.assertEqual(K.B.U.encode(poly),row['polynomial'])
            self.assertEqual(spec,row['selected_spec'])

    def test_default_kernel_and_recovery(self):
        path=Path(__file__).resolve().parents[1]/'research/burden_expanded_52_20261015/final.json.gz'
        rows=json.loads(gzip.decompress(path.read_bytes()))['records']
        row=min(rows,key=lambda r:len(r['selected_spec']['order']));spec=row['selected_spec']
        with tempfile.TemporaryDirectory() as temp:
            store=Store(Path(temp)/'work.sqlite');events=[]
            def stop(event):
                events.append(event)
                if event['event']=='checkpoint':raise InterruptedError('worker stopped')
            with self.assertRaises(InterruptedError):
                P.evaluate(spec,store,initial_slots=1,initial_updates=1,checkpoint_interval=1,progress=stop)
            self.assertTrue(any(e['event']=='cap_increased' for e in events))
            poly,result=P.evaluate(spec,store,checkpoint_interval=1)
            self.assertEqual(K.B.U.encode(poly),row['polynomial'])
            self.assertEqual(result['kernel'],'packed-polynomial-sharing')
            self.assertEqual(P.evaluate(spec,store),(poly,result))
            # Checkpoint deserialization must not change the arithmetic trace
            # or the adaptive packed representations.
            other=Store(Path(temp)/'uninterrupted.sqlite')
            direct,direct_result=P.evaluate(spec,other,checkpoint_interval=1000)
            self.assertEqual((poly,result),(direct,direct_result))
            task=result['task'];latest=max(map(int,store.slots(task,'packed_commit')))
            self.assertEqual(store.slots(task,'packed_commit'),[str(latest)])
            meta=store.get(task,'packed_commit',latest)
            self.assertTrue(R.load(store,task,meta))
            with self.assertRaises(ValueError):R.load(store,task,dict(meta,bins=-1))
            with self.assertRaises(ValueError):R.load(store,task,dict(meta,chunks=['missing']))
            with self.assertRaises(ValueError):store.put(task,'result',0,{})
            with self.assertRaises(RuntimeError):P.evaluate(spec,store,sources={})

if __name__=='__main__':unittest.main()
