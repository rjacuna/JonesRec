import unittest
from warm_batch import validate

class AdmissionTests(unittest.TestCase):
    def test_rejects_overcommit_and_overlapping_stores(self):
        jobs=[{'workers':2,'memory_bytes':10,'directory':'/tmp/job-a'}]
        validate(jobs,4,20)
        with self.assertRaises(ValueError):validate(jobs,2,20)
        with self.assertRaises(ValueError):validate(jobs,4,9)
        with self.assertRaises(ValueError):validate(jobs+[{**jobs[0],'directory':'/tmp/job-a/child'}],8,20)

if __name__=='__main__':unittest.main()
