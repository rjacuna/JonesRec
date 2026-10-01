"""Run: sage -python -m unittest discover -s aj -p test_factor_discovery.py"""
import unittest
from factor_discovery import (decide_coefficient_space, rectangular_space,
                             universal_residual_recurrence, right_gcd_factor, reduce_in_rectangle)
from reduce_window import residual


class CoefficientSpaceTests(unittest.TestCase):
    def check(self, result, value):
        for G in result['operators']:
            for n in range(12):
                values = {n+b:value(n+b) for b,j,e in G}
                self.assertFalse(residual(G, values, n))

    def test_multiple_parameter_family(self):
        P = {(1,0,0):1,(0,0,0):-1}
        value = lambda n: {0:1}
        r = decide_coefficient_space(P, rectangular_space(1,2), value)
        self.assertEqual(r['parameter_dimension'], 3)
        self.assertFalse(r['complete_factor_cover'])
        self.check(r, value)

    def test_only_combination_annihilates(self):
        P = {(1,0,0):1,(0,0,0):-1}
        r = decide_coefficient_space(P, [{(0,0,0):1},{(1,0,0):1}], lambda n:{0:1})
        self.assertEqual(r['parameter_dimension'], 1)
        self.check(r, lambda n:{0:1})

    def test_prefix_is_not_discarded(self):
        P = {(1,0,0):1}  # delta_0: E F=0 pointwise
        value = lambda n: {0:1} if n == 0 else {}
        r = decide_coefficient_space(P, rectangular_space(0,1), value)
        self.assertEqual(r['parameter_dimension'], 1)
        self.assertEqual(r['certificate']['cutoff'], 1)
        self.assertTrue(all(G for G in r['operators']))
        self.check(r, value)
        s = decide_coefficient_space(P, [{(0,0,0):1}], value)
        self.assertEqual(s['parameter_dimension'], 0)

    def test_nonconstant_q_holonomic(self):
        P = {(1,0,0):1,(0,1,0):-1}
        value = lambda n: {n*(n-1)//2:1}
        r = decide_coefficient_space(P, rectangular_space(1,1), value)
        self.assertEqual(r['parameter_dimension'], 1)
        self.check(r, value)

    def test_order_zero_input(self):
        r = decide_coefficient_space({(0,0,0):1}, rectangular_space(1,1), lambda n:{})
        self.assertEqual(r['parameter_dimension'], 4)
        self.assertEqual(r['certificate']['cutoff'], 0)

    def test_denominator_clearing_singularity_keeps_prefix(self):
        P = {(0,1,0):1,(0,0,0):-1}
        value = lambda n: {0:1} if n == 0 else {}
        r = decide_coefficient_space(P, [{(0,0,0):1}], value)
        self.assertEqual(r["parameter_dimension"], 0)
        self.assertEqual(r["certificate"]["recurrence_onset"], 1)

    def test_noncommutative_right_gcd(self):
        from reduce_window import multiply
        from reduce_search import order
        B = {(1,0,0):1,(0,1,0):-1}
        P = multiply({(1,0,0):1,(0,0,0):-2}, B)
        G = multiply({(1,0,0):1,(0,0,0):-3}, B)
        r = right_gcd_factor(P, G)
        T, found, D = r['proposal']
        self.assertEqual(order(found), 1)
        self.assertEqual(multiply(T, found), multiply(D, P))
        U, same, scale = r['divides_candidate']
        self.assertEqual(same, found)
        self.assertEqual(multiply(U, found), multiply(scale, G))

    def test_discovered_gcd_requires_scalar_prefix_repair(self):
        from reduce_search import order
        P = {(2,0,0):1,(1,0,0):-1}
        value = lambda n: {0:2 if n == 0 else 1}
        r = reduce_in_rectangle(P, value, 1, 1)
        self.assertEqual(r['status'], 'reduced')
        self.assertEqual(order(r['result']), 1)
        self.assertTrue(any(step.get('prefix_repaired') for step in r['steps']))
        self.assertEqual(r['minimality'], 'not_certified')
        self.check(dict(operators=[r['result']]), value)

    def test_missing_values_reported(self):
        def value(n):
            raise LookupError(f'exact F({n}) required')
        r = reduce_in_rectangle({(1,0,0):1,(0,0,0):-1}, value, 0, 0)
        self.assertEqual(r['status'], 'needs_values')
        self.assertEqual(r['steps'], [])

    def test_cli(self):
        import tempfile, json
        from pathlib import Path
        from factor_discovery import main
        with tempfile.TemporaryDirectory() as d:
            inp, out = Path(d)/'input.json', Path(d)/'output.json'
            inp.write_text(json.dumps(dict(P=[[2,0,0,1],[1,0,0,-1]],
                values={str(n): [[0,2 if n == 0 else 1]] for n in range(20)})))
            main([str(inp),'--E-order','1','--Q-degree','1','--output',str(out)])
            report = json.loads(out.read_text())
            self.assertEqual(report['status'], 'reduced')
            self.assertFalse(report['complete_factor_cover'])
            self.assertEqual(report['accepted_steps'], 1)

    def test_empty_space_rejected(self):
        with self.assertRaises(ValueError):
            universal_residual_recurrence({(1,0,0):1}, [])

    def test_backward_metadata_removes_shift_exactly(self):
        from factor_discovery import backward_residual_metadata
        from reduce_window import multiply
        R = {(3,0,0):1,(2,1,4):1,(2,0,0):-1}
        data = backward_residual_metadata(R,5)
        self.assertEqual(data['backward_shift'],2)
        self.assertEqual(data['backward_onset'],7)
        self.assertEqual(multiply({(2,0,0):1},data['backward_recurrence']),R)
        self.assertEqual(data['backward_recurrence'][(0,1,2)],1)

    def test_backward_metadata_accounts_for_late_trailing_zero(self):
        from factor_discovery import backward_residual_metadata
        data = backward_residual_metadata({(1,0,0):1,(0,1,0):1,(0,0,20):-1},0)
        self.assertEqual(data['backward_onset'],21)


if __name__ == '__main__':
    unittest.main()
