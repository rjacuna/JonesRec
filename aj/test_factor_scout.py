import unittest
from factor_scout import scout
class Scout(unittest.TestCase):
    def test_planted_and_scalar_family(self):
        vals=[pow(2,n,101) for n in range(12)]
        self.assertEqual(scout(vals,1,0,2,101)['kernel_dimension'],1)
        self.assertEqual(scout(vals,1,1,2,101)['kernel_dimension'],2)
    def test_too_small_space(self):
        vals=[pow(2,n*n,101) for n in range(12)]
        self.assertEqual(scout(vals,1,0,2,101)['kernel_dimension'],0)
    def test_invalid_specialization(self):
        with self.assertRaises(ValueError):scout([1,2],1,0,0,101)
        with self.assertRaises(ValueError):scout([1,2],1,0,2,100)
    def test_missing_terms(self):
        with self.assertRaises(ValueError):scout([1],1,0,2,101,[0])
if __name__=='__main__':unittest.main()
