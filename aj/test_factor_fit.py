import unittest
from factor_fit import fit_space,reduce_by_fitting
from factor_discovery import rectangular_space
from reduce_window import multiply

class FastFit(unittest.TestCase):
    def test_true_fit_is_independently_retained(self):
        B={(1,0,0):1,(0,0,1):-1};T={(1,0,0):1,(0,0,0):-2}
        result=reduce_by_fitting(multiply(T,B),lambda n:{n:1},1,0,[0])
        self.assertEqual(result['result'],B)
        self.assertEqual(result['steps'][0]['status'],'proved_pointwise_under_input_premise')
        self.assertEqual(result['minimality'],'not_certified')

    def test_false_one_window_fit_is_not_retained(self):
        P=multiply({(1,0,0):1,(0,0,0):-2},{(1,0,0):1,(0,2,1):-1})
        result=reduce_by_fitting(P,lambda n:{n*n:1},1,0,[0])
        self.assertEqual(result['result'],P)
        self.assertFalse(result['steps'])

    def test_false_fit_exists_without_annihilation_claim(self):
        fit=fit_space(rectangular_space(1,0),lambda n:{n*n:1},[0])
        self.assertEqual(fit['parameter_dimension'],1)
        self.assertEqual(fit['status'],'untrusted_finite_fit')

    def test_invalid_windows(self):
        with self.assertRaises(ValueError):
            fit_space(rectangular_space(1,0),lambda n:{},[0,0])

if __name__=='__main__':unittest.main()
