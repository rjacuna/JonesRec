"""Sage tests for modular quotient profiling and exact Riccati checks."""
import unittest
from factor_lift_probe import quotient_profile
from reduce_window import multiply


class QuotientProbeTests(unittest.TestCase):
    def test_planted_small_cofactor(self):
        B={(1,0,0):1,(0,1,0):-1}
        L=multiply({(1,0,0):1,(0,0,0):-2},
                   {(1,0,0):1,(0,0,0):-3})
        P=multiply(L,B)
        report=dict(prime=1009,q_sample=2,kernel_dimension=1,
                    cells=[[0,0],[0,1],[1,0],[1,1]],kernel_basis=[[0,-1,1,0]])
        r=quotient_profile(P,report)
        self.assertEqual(r['quotient_order'],2)
        self.assertEqual([a['degree'] for a in r['primitive_quotient_coefficients']],[0,0,0])
        self.assertEqual({a['scalar'] for a in r['bounded_riccati_hits']},{2,3})

    def test_nonfactor_rejected(self):
        report=dict(prime=1009,q_sample=2,kernel_dimension=1,
                    cells=[[0,0],[1,0]],kernel_basis=[[-7,1]])
        with self.assertRaises(ArithmeticError):
            quotient_profile({(3,0,0):1,(0,0,0):-1},report)


if __name__=='__main__':unittest.main()
