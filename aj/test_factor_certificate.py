"""Run under Sage; kernel tests via --kernel."""
import unittest
import sys
import tempfile
from pathlib import Path
from factor_discovery import decide_coefficient_space, rectangular_space
from factor_certificate import certificate_for_candidate, residual_identity, check_and_publish
from reduce_window import multiply

class Certificates(unittest.TestCase):
    def test_discovered_combination(self):
        P={(2,0,0):1,(1,0,0):-3,(0,0,0):2}
        f=lambda n:{0:1}
        result=decide_coefficient_space(P,rectangular_space(1,0),f)
        G=result['operators'][0]
        cert=certificate_for_candidate(P,G,result['certificate']['recurrence'],f)
        self.assertEqual(multiply(cert['T'],G),multiply(cert['U'],P))
        self.assertEqual(cert['check']['status'],'conditional_pointwise_zero')
        self.assertIn('pointwise_annihilates',cert['source'])
        if KERNEL:
            with tempfile.TemporaryDirectory() as tmp:
                check_and_publish(cert['source'],Path(tmp)/'Accepted.lean')

    def test_bad_identity(self):
        with self.assertRaises(ValueError):
            residual_identity({(1,0,0):1,(0,0,0):-1},{(0,0,0):1},{(0,0,0):1})

    def test_wrong_sequence_value(self):
        P={(1,0,0):1,(0,0,0):-1}
        with self.assertRaises(ValueError):
            certificate_for_candidate(P,P,{(1,0,0):1,(0,0,0):-1},
                                      lambda n:{0:1} if n==0 else {0:2})

KERNEL='--kernel' in sys.argv
if KERNEL: sys.argv.remove('--kernel')
if __name__=='__main__': unittest.main()
