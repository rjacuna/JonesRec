import unittest
from ahat_budget import operator_metrics,normalize_q_height


class OperatorMetricsTests(unittest.TestCase):
    def test_laurent_coefficient_height(self):
        metrics=operator_metrics({(2,3,-5):1,(2,3,7):2,(0,0,1):1})
        self.assertEqual(metrics['E_order'],2)
        self.assertEqual(metrics['Q_degree'],3)
        self.assertEqual(metrics['A_height'],48)
        self.assertEqual(metrics['height_witnesses'][0]['A_denominator_degree'],28)

    def test_color_shift_is_accounted_for(self):
        op={(1,2,1):3}
        self.assertEqual(operator_metrics(op)['A_height'],4)
        shifted=operator_metrics(op,'color_N')
        self.assertEqual(shifted['q_support'],[-1,-1])
        self.assertEqual(shifted['A_height'],4)

    def test_invalid_or_zero_candidates(self):
        for op in ({},{(1,0,0):0},{(-1,0,0):1},{(0,-1,0):1}):
            with self.assertRaises(ValueError):
                operator_metrics(op)

    def test_global_monomial_scaling_minimizes_height(self):
        op={(1,0,-3):1,(1,0,2):1,(0,1,11):2}
        shift,normalized=normalize_q_height(op)
        height=operator_metrics(normalized)['A_height']
        self.assertEqual(shift,4)
        self.assertEqual(height,28)
        for s in range(-5,15):
            scaled={(b,j,e-s):c for (b,j,e),c in op.items()}
            self.assertLessEqual(height,operator_metrics(scaled)['A_height'])


if __name__=='__main__':
    unittest.main()
