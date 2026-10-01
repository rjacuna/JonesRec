"""Discovery, right division, and threshold-preserving recursive reduction."""
import unittest
from reduce_search import right_divide_monic, discover_monomial_factors, reduce_candidates, first_order_witness, lean_chain
from reduce_window import multiply, prepare_reduction


class Search(unittest.TestCase):
    def test_noncommutative_division(self):
        B = {(1, 0, 0): 1, (0, 1, 1): -1}
        T = {(2, 2, -3): 2, (0, 0, 0): 3}
        P = multiply(T, B)
        self.assertEqual(right_divide_monic(P, B), (T, {}))
        # Opposite multiplication has a different quotient/remainder.
        self.assertNotEqual(right_divide_monic(multiply(B, T), B), (T, {}))

    def test_discovery_uses_sequence(self):
        B = {(1, 0, 0): 1, (0, 0, 1): -1}
        T = {(1, 0, 0): 1, (0, 0, 0): -2}
        P = multiply(T, B)
        oracle = lambda op: discover_monomial_factors(op, range(2), [0], [1, 2])
        r = reduce_candidates(P, {0: {0: 1}, 1: {1: 1}, 2: {2: 1}}, oracle)
        self.assertEqual(r['result'], B)
        self.assertEqual(r['minimality'], 'not_certified')
        self.assertTrue(any(c['status'] == 'window_failed' for c in r['attempts']))

    def test_recursive_threshold(self):
        B = {(1, 0, 0): 1, (0, 0, 1): -1}
        T = {(1, 0, 0): 1, (0, 0, 0): -2}
        L = multiply({(0, 1, 0): 1, (0, 0, 3): -1}, T)
        middle, P = multiply(T, B), multiply(L, multiply(T, B))
        def oracle(op):
            if op == P: yield L, middle
            elif op == middle: yield T, B
        vals = {n: {n: 1} for n in range(4, 7)}
        r = reduce_candidates(P, vals, oracle)
        self.assertEqual(r['result'], B)
        self.assertEqual([s['check']['window_start'] for s in r['steps']], [4, 4])
        self.assertEqual(r['steps'][1]['check']['valid_from'], 4)

    def test_already_first_order(self):
        B = {(1, 0, 0): 1, (0, 1, -1): -2}
        vals = {5: {10: 3}}
        r = reduce_candidates(B, vals, lambda _: [])
        self.assertFalse(r['steps'])
        self.assertEqual(first_order_witness(r, vals), 5)
        self.assertIn('theorem minimal', lean_chain(r, vals))
        self.assertIsNone(first_order_witness(r, {5: {}}))

    def test_missing_values(self):
        B = {(1, 0, 0): 1, (0, 0, 1): -1}
        T = {(1, 0, 0): 1, (0, 0, 0): -2}
        r = reduce_candidates(multiply(T, B), {}, lambda _: [(T, B)])
        self.assertEqual(r['status'], 'needs_values')
        self.assertFalse(r['steps'])

    def test_left_scaling(self):
        B = {(1, 0, 0): 1, (0, 0, 1): -1}
        T = {(1, 0, 0): 1, (0, 0, 0): -2}
        D = {(0, 1, 0): 1, (0, 0, 0): 1}
        r = prepare_reduction(multiply(T, B), multiply(D, T), B,
                              {1: {1: 1}, 2: {2: 1}}, scale=D)
        self.assertEqual(r['status'], 'conditional_zero_tail')


if __name__ == '__main__':
    unittest.main()
