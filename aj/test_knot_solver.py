"""Run with sage -python aj/test_knot_solver.py."""
import os
import sys
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from knot_solver import knot_solver
import pipeline
from qholo import _verified_margin


class KnotSolverTests(unittest.TestCase):
    def test_kernel_selection_and_scope_restoration(self):
        from hologuess import _qhsolve
        from hologuess._kernels import active_kernel, kernel_scope
        with kernel_scope('auto') as installed:
            with patch.dict(os.environ, JONESREC_KERNEL_BACKEND='auto'):
                with knot_solver() as (solver, name):
                    self.assertIs(solver, _qhsolve)
                    self.assertEqual(name, 'numpy' if installed is None else 'flint')
                    self.assertIs(active_kernel(), installed)
                with knot_solver('numpy') as (solver, name):
                    self.assertIs(solver, _qhsolve)
                    self.assertEqual(name, 'numpy')
                    self.assertIsNone(active_kernel())
                self.assertIs(active_kernel(), installed)
        with patch.dict(os.environ, JONESREC_KERNEL_BACKEND='qhsolve'):
            with knot_solver() as (solver, name):
                self.assertEqual(solver.__name__, name)
                self.assertEqual(name, 'qhsolve')
        with self.assertRaises(ValueError):
            with knot_solver('other'):
                pass

    def test_standalone_fallback_and_explicit_selection(self):
        with patch.dict(sys.modules, {'hologuess':None}):
            with knot_solver('auto') as (solver, name):
                self.assertEqual(name, 'qhsolve')
            with self.assertRaises(ModuleNotFoundError):
                with knot_solver('flint'):
                    pass

    def test_margin_evidence(self):
        dim = lambda margin: max(0, margin - 5)
        self.assertIsNone(_verified_margin(dim, 0, 3, dim(3)))
        self.assertEqual(_verified_margin(dim, 0, 6, dim(6)), 6)
        self.assertEqual(_verified_margin(dim, 0, 407, dim(407)), 6)
        self.assertIsNone(_verified_margin(lambda m:2, 0, 9, 2))
        self.assertIsNone(_verified_margin(lambda m:1, 0, 9, 1))
        self.assertEqual(_verified_margin(lambda m:1, 4, 4, 1), 4)

    def test_named_jones_source_uses_actual_kauffman_points(self):
        import numpy as np
        from hologuess import PointSampler
        import qholo
        honest = [{0:1}, {1:1}, {-1:2}]
        seq = qholo.JonesSequence('sample', honest, None, None, 1, 2, PointSampler())
        calls = []
        evaluate = qholo.eval_laurent
        def observed(polys, q, p):
            calls.append(len(q))
            return evaluate(polys, q, p)
        batches = ((2,3), (2,3,4), (3,2,4))
        with patch.object(qholo, 'eval_laurent', observed), \
             patch.object(qholo, 'points_for', side_effect=map(np.asarray, batches)):
            for batch in batches:
                points, values = seq.at(101,len(batch))
                q = [pow(g,-4,101) for g in batch]
                self.assertEqual(list(points), q)
                self.assertEqual(values.tolist(), [[1]*len(q), q, [2*pow(g,-1,101)%101 for g in q]])
        self.assertEqual(calls, [2,1,3])

    def test_pipeline_forwards_backend_to_both_children(self):
        options=SimpleNamespace(kernel_backend='numpy', max_colours=1200, max_order=20,
                                primes=3, procs=12, max_points=0)
        knot=SimpleNamespace(name='6_1')
        with patch.object(pipeline,'_run',return_value=(True,'')) as launch, \
             patch.object(pipeline,'op_done',return_value=True):
            self.assertTrue(pipeline.stage_recC(knot, options))
            self.assertTrue(pipeline.stage_ahat(knot, options))
            for call in launch.call_args_list:
                command=call.args[-1]
                self.assertEqual(command[command.index('--kernel-backend')+1], 'numpy')


if __name__ == '__main__':
    unittest.main()
