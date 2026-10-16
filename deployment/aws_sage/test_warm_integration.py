"""Run under Sage: warm-job failure preserves the preceding certificate."""
import json,tempfile,unittest
from pathlib import Path
from warm_batch import run

ROOT=Path(__file__).resolve().parents[2]

class WarmRecoveryTests(unittest.TestCase):
    def test_failed_job_preserves_completed_work_and_resumes(self):
        with tempfile.TemporaryDirectory() as tmp:
            first=Path(tmp)/'first';second=Path(tmp)/'second';second.mkdir()
            (second/'input.json.gz').write_bytes(b'conflicting immutable input')
            jobs=[{'knot':'3_1','directory':str(p),'workers':1,'memory_bytes':2**30} for p in [first,second]]
            inputs=ROOT/'research/cloud_benchmark_20261016/frozen_inputs.json.gz'
            with self.assertRaises(ValueError):run(inputs,jobs,2,2*2**30,max_jobs=1)
            before=json.loads((first/'result.json').read_text())
            recovered=run(inputs,jobs[:1],2,2*2**30,max_jobs=1)
            self.assertEqual(recovered['results'][0]['result'],before)
            self.assertTrue(before['annihilation_certified'])
            self.assertFalse(before['independent_replay'])

if __name__=='__main__':unittest.main()
