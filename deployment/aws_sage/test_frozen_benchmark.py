"""Small exact regression for optional replay and immutable benchmark modes.

Run with sage -python -m unittest discover -s deployment/aws_sage -p test_frozen_benchmark.py.
"""
import gzip,json,tempfile,unittest
from pathlib import Path
from run_frozen_benchmark import ROOT,run_family
from skein_store import digest

class FrozenBenchmarkReplayTests(unittest.TestCase):
    def test_default_certifies_without_replay_and_explicit_replay_checks_export(self):
        bundle=json.loads(gzip.decompress((ROOT/'research/cloud_benchmark_20261016/frozen_inputs.json.gz').read_bytes()))
        family=next(f for f in bundle['families'] if f['knot']=='3_1')
        with tempfile.TemporaryDirectory() as tmp:
            plain=Path(tmp)/'plain';replayed=Path(tmp)/'replayed'
            first=run_family(family,digest(bundle),plain,1)
            self.assertTrue(first['annihilation_certified'])
            self.assertFalse(first['independent_replay'])
            self.assertNotIn('independent_replay',[s['stage'] for s in first['stages']])
            self.assertFalse((plain/'replay.sqlite').exists())
            self.assertTrue((plain/'U.json.gz').exists())
            self.assertTrue((plain/'V.json.gz').exists())
            self.assertTrue((plain/'A_certificate.json').exists())
            self.assertEqual(run_family(family,digest(bundle),plain,1),first)
            with self.assertRaisesRegex(ValueError,'immutable export conflict'):
                run_family(family,digest(bundle),plain,1,replay=True)
            second=run_family(family,digest(bundle),replayed,1,replay=True)
            self.assertTrue(second['independent_replay'])
            self.assertTrue(second['annihilation_certified'])
            self.assertIn('independent_replay',[s['stage'] for s in second['stages']])
            self.assertTrue((replayed/'replay.sqlite').exists())
            self.assertEqual(first['residual'],second['residual'])

if __name__=='__main__':unittest.main()
