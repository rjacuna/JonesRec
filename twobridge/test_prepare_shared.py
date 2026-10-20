"""Exact kernel equivalence and crash-safe preparation recovery."""
import copy
import gzip
import json
from pathlib import Path
import tempfile
import unittest

import structural_burden as B
import shared_polynomial_burden as S
import prepare_shared as P
from skein_store import Store


class Preparation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path=Path(__file__).resolve().parents[1]/'research/burden_expanded_52_20261015/final.json.gz'
        cls.rows=json.loads(gzip.decompress(path.read_bytes()))['records']

    def test_all_twenty_exact_outputs_and_shared_counters(self):
        for row in self.rows:
            spec=row['selected_spec'];before=copy.deepcopy(spec)
            poly,stats=S.audit(spec)
            self.assertEqual(B.U.encode(poly),row['polynomial'])
            self.assertEqual(stats,row['shared_stats'])
            self.assertEqual(spec,before)

    def test_resume_caps_immutability_and_corruption(self):
        spec=min((r['selected_spec'] for r in self.rows),key=lambda s:len(s['order']))
        with tempfile.TemporaryDirectory() as temp:
            store=Store(Path(temp)/'work.sqlite');sources=P.source_identity()
            task=P.task_identity(spec,sources);events=[]
            def interrupt(event):
                events.append(event)
                if event['event']=='checkpoint':raise InterruptedError('simulated worker death')
            with self.assertRaises(InterruptedError):
                P.evaluate(spec,store,kernel="scalar",initial_slots=1,initial_updates=1,
                           checkpoint_interval=1,progress=interrupt,sources=sources)
            self.assertTrue(any(e['event']=='cap_increased' for e in events))
            layer=int(store.slots(task,'checkpoint_commit')[-1])
            self.assertEqual(layer,1)
            poly,result=P.evaluate(spec,store,kernel="scalar",checkpoint_interval=1,sources=sources)
            expected,stats=S.audit(spec)
            self.assertEqual(poly,expected)
            self.assertEqual(result['total_updates_including_templates'],stats['total_updates_including_templates'])
            self.assertEqual(P.evaluate(spec,store,kernel="scalar",sources=sources),(poly,result))
            with self.assertRaises(ValueError):store.put(task,'result',0,{})
            with self.assertRaises(RuntimeError):P.evaluate(spec,store,kernel="scalar",sources={})
            layer=max(map(int,store.slots(task,'checkpoint_commit')))
            self.assertEqual(store.slots(task,'checkpoint_commit'),[str(layer)])
            manifest=store.get(task,'laurent_frontier',layer)
            with self.assertRaises(ValueError):
                from skein_checkpoints import load_frontier
                load_frontier(store,task,dict(manifest,term_count=-1))


if __name__=='__main__':unittest.main()
