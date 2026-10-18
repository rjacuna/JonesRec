"""Exact destination partition tests, including out-of-order completion."""
import gzip,json,unittest
from pathlib import Path
from split_pilot import C,split_step,chunk_work

class ReverseMapper:
    def map(self,payloads,**kwargs):return [chunk_work(p) for p in reversed(payloads)]

class SplitTests(unittest.TestCase):
    def test_serialized_frontiers_and_counters_match_every_layer(self):
        root=Path(__file__).resolve().parents[2]
        rows=json.loads(gzip.decompress((root/'research/burden_expanded_52_20261015/final.json.gz').read_bytes()))['records']
        for row in rows[:3]:
            frontier=C.initial()
            stats=dict(group_seconds=0.,arithmetic_transport_seconds=0.,intern_seconds=0.,layers=0,split_layers=0)
            for plan in C.plans(row['selected_spec']):
                expected,counters=C.step(frontier,plan)
                actual,split_counters=split_step(frontier,plan,ReverseMapper(),stats,minimum=0)
                self.assertEqual(actual,expected)
                self.assertEqual(split_counters,counters)
                frontier=actual
            self.assertGreater(stats['split_layers'],0)

if __name__=='__main__':unittest.main()
