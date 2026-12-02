"""Exact gamma-family and restart checks (run with sage -python)."""
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'twobridge/symbolic_fusion_runtime'), str(ROOT / 'twobridge')]
import checkpoints as C
import generic as G
from gamma_insertions import moments
import run as R


class SlideBaseReuseTests(unittest.TestCase):
    def test_successive_insertions_match_independent_powers(self):
        weights = {G.bb + G.bb: (G.A + G.u) / (G.A - G.u),
                   G.bb + G.bb + 2: 1 / (G.A + G.v),
                   G.bb + G.bb - 2: G.A - G.v}
        for k, value in moments(weights, range(9)):
            expected = sum(c * (-G.power(ch + ch + 2)
                                 - 1 / G.power(ch + ch + 2)) ** k
                           for ch, c in weights.items())
            self.assertEqual(value, expected)
        sparse = dict(moments(weights, (1, 4, 7)))
        all_values = dict(moments(weights, range(8)))
        self.assertEqual(sparse, {k: all_values[k] for k in (1, 4, 7)})

    def test_zero_family_and_invalid_exponents(self):
        self.assertEqual(list(moments({}, (0, 2))), [(0, G.F(0)), (2, G.F(0))])
        self.assertEqual(list(moments({G.bb: G.F(1)}, ())), [])
        for exponents in ((-1,), (1, 1), (2, 1), (True,), (0.5,)):
            with self.assertRaises(ValueError):
                list(moments({}, exponents))

    def test_each_base_closure_is_evaluated_once(self):
        design = {'rank': 4, 'designs': {
            s: {'maximum_power': 5} for s in ('left', 'right')}}
        expected = [{(0, 0, 0, k): 1} for k in range(6)]
        with patch.object(R, 'compute', return_value=expected) as compute, \
             patch.object(R, 'emit'):
            values, info = R.compute_slide_families(design)
        self.assertEqual([call.args[0] for call in compute.call_args_list], ['left', 'right'])
        self.assertEqual(values, {'left': expected, 'right': expected})
        self.assertEqual(info['method'], 'base-closure-channel-weights')
        self.assertEqual(info['powers_per_closure'], 6)

    def test_saved_families_skip_contraction_and_validate_length(self):
        rows = [[[0, 0, 0, k, 1]] for k in range(6)]
        design = {'rank': 4, 'saved_slides': {s: rows for s in ('left', 'right')}}
        with patch.object(R, 'compute', side_effect=AssertionError('recomputed saved family')), \
             patch.object(R, 'emit'):
            values, info = R.compute_slide_families(design)
            self.assertEqual(len(values['left']), 6)
            self.assertEqual(info['method'], 'saved-polynomials')
            design['saved_slides']['right'] = rows[:1]
            with self.assertRaisesRegex(ValueError, 'not enough'):
                R.compute_slide_families(design)

    def test_missing_moments_reuse_completed_base_weights(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            store = C.Store(root / 'checkpoints', {})
            results = C.Results(root / 'results', store.identity)
            store.save('left-weights', {'weights': {G.bb + G.bb: G.F(1)},
                                       'index': 1, 'complete': True})
            for k in (0, 2):
                results.save(f'left_moment_{k}.json', [[0, 0, 0, k, 1]])
            try:
                with patch.multiple(R, create=True, STORE=store, OUT=root / 'results', RESULTS=results,
                                    START=time.monotonic(), PEAK=0), \
                     patch.object(R, 'emit'), \
                     patch.object(R, 'contract', side_effect=AssertionError('recomputed base word')), \
                     patch.object(R, 'fuse', side_effect=AssertionError('recoupled base word')), \
                     patch.object(R, 'descend', wraps=R.descend) as descend:
                    design = {'maximum_power': 5, 'framing': 0}
                    values = R.compute_central('left', design)
                    self.assertEqual(values, [{(0, 0, 0, k): 1} for k in range(6)])
                    self.assertEqual(descend.call_count, 4)
                    self.assertEqual(R.compute_central('left', design), values)
                    self.assertEqual(descend.call_count, 4)
            finally:
                store.close()


if __name__ == '__main__':
    unittest.main()
