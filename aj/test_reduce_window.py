"""Exact factor-window checks, including a delayed leading singularity."""
import unittest
from reduce_window import multiply, prepare_reduction
from pretty import action_legend, pretty, parse_op


class ReductionWindow(unittest.TestCase):
    def test_ore_order(self):
        E, Q = {(1, 0, 0): 1}, {(0, 1, 0): 1}
        self.assertEqual(multiply(E, Q), {(1, 1, 1): 1})
        self.assertNotEqual(multiply(E, Q), multiply(Q, E))

    def test_planted_annihilator(self):
        # F(N)=q^N; B=E-q; T=E-2.
        B, T = {(1, 0, 0): 1, (0, 0, 1): -1}, {(1, 0, 0): 1, (0, 0, 0): -2}
        r = prepare_reduction(multiply(T, B), T, B, {0: {0: 1}, 1: {1: 1}})
        self.assertEqual(r['status'], 'conditional_zero_tail')
        self.assertTrue(r['proper_reduction'])
        self.assertEqual(r['required_indices'], [0, 1])

    def test_delayed_singularity(self):
        # F is zero until 6 and one thereafter; T=(Q-q^5)(E-1).
        T = multiply({(0, 1, 0): 1, (0, 0, 5): -1},
                     {(1, 0, 0): 1, (0, 0, 0): -1})
        B = {(0, 0, 0): 1}
        with self.assertRaisesRegex(ValueError, 'missing exact F values'):
            prepare_reduction(T, T, B, {n: {} for n in range(6)})
        r = prepare_reduction(T, T, B, {6: {0: 1}})
        self.assertEqual(r['window_start'], 6)
        self.assertEqual(r['status'], 'window_failed')

    def test_bad_identity(self):
        with self.assertRaisesRegex(ValueError, 'P != T'):
            prepare_reduction({(0, 0, 0): 2}, {(0, 0, 0): 1}, {(0, 0, 0): 1}, {})

    def test_order_zero(self):
        B = {(1, 0, 0): 1}
        r = prepare_reduction(B, {(0, 0, 0): 1}, B, {})
        self.assertEqual(r['window_length'], 0)
        self.assertFalse(r['proper_reduction'])

    def test_habiro_notation(self):
        B = {(1, 0, 0): 1, (0, 1, 2): 1}
        for style in ('ascii', 'unicode', 'latex'):
            text = action_legend('C', style=style) + '\n' + pretty(B, 'C', style)
            self.assertIn('(Q C)(k) = q^(k) C(k)', text)
            self.assertEqual(parse_op(text, 'C'), B)


if __name__ == '__main__':
    unittest.main()
