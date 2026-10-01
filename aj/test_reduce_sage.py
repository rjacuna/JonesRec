"""Exact rational Ore division; run with sage -python."""
import unittest
from reduce_sage import right_factor_certificate
from reduce_window import multiply


class RationalDivision(unittest.TestCase):
    def test_nonmonic_denominator_clearing(self):
        G = {(1, 0, 0): 1, (0, 0, 1): -1}
        L = {(1, 0, 0): 1, (0, 0, 0): -2}
        B = multiply({(0, 1, 0): 1, (0, 0, 0): 1}, G)
        P = multiply(L, G)
        T, candidate, D = right_factor_certificate(P, B)
        self.assertEqual(candidate, B)
        self.assertEqual(multiply(T, B), multiply(D, P))
        self.assertTrue(any(j > 0 for _, j, _ in D))
        self.assertIsNone(right_factor_certificate(P, {(1, 0, 0): 1, (0, 0, 0): -3}))

    def test_laurent_twisted_division(self):
        B = {(1, 1, -2): 3, (0, 0, -1): -2}
        L = {(2, 2, -3): 2, (0, 0, 0): 3}
        P = multiply(L, B)
        T, _, D = right_factor_certificate(P, B)
        self.assertEqual(multiply(T, B), multiply(D, P))


if __name__ == '__main__':
    unittest.main()
