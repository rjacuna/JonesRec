"""Regression for the common connector through both production converters.

Run with Sage's Python because the fusion compiler imports the TL evaluator.
These checks test the binding bug; they do not prove the handle-slide relation.
"""
import json
import unittest
from fractions import Fraction as F
from unittest.mock import patch

import punctured_fusion
from le_geometry import as_curve
from slide_geometry import slide
from vertex_perturbation import horizontal_vertex, sweep_vertex


class CommonConnectorTest(unittest.TestCase):
    def test_production_converters(self):
        for parameters in ((3, 1), (5, 3), (13, 5), (27, 17)):
            with self.subTest(parameters=parameters):
                left, right = slide(*parameters)
                # Match the actual string-valued polygon serialization. No
                # object metadata or implicit vertex IDs survive this step.
                def reload(points):
                    encoded = json.dumps([[str(x) for x in v] for v in points])
                    return [tuple(map(F, v)) for v in json.loads(encoded)]
                left, right = reload(left), reload(right)
                li = (-3, -2, -1, 0)
                ri = (0, -1, -2, -3)
                self.assertEqual([left[i] for i in li], [right[i] for i in ri])

                lc, rc = as_curve(left), as_curve(right)
                self.assertEqual([lc.v[i] for i in li], [rc.v[i] for i in ri])
                self.assertEqual([lc.layers[i][0] for i in li],
                                 [rc.layers[i][0] for i in ri])

                # Capture the vertices that compile_morse actually passes to
                # its checker, then run that checker normally.
                converted = []
                check = punctured_fusion.compile_generic_events
                def capture(points):
                    converted.append(points[0])
                    return check(points)
                with patch.object(punctured_fusion, 'compile_generic_events', capture):
                    for curve in (left, right):
                        punctured_fusion.compile_morse(
                            [curve], horizontal_shear=F(10), loop_slice=F(1, 2))
                self.assertEqual([converted[0][i] for i in li],
                                 [converted[1][i] for i in ri])

    def test_coordinate_identity_and_bounds(self):
        # Rational canonicalization includes equivalent source spellings.
        a = (F(1, 2), F(2, 3), F(3, 4))
        b = tuple(F(str(x)) for x in a)
        self.assertEqual(horizontal_vertex(a), horizontal_vertex(b))
        self.assertEqual(sweep_vertex(a), sweep_vertex(b))
        for shift in (0, 1, 10**6):
            moved = horizontal_vertex(a, shift)
            self.assertTrue(0 <= moved[0]-a[0] < F(100, 10**11))
            self.assertTrue(0 <= moved[1]-a[1] < F(102, 10**11))
            self.assertEqual(moved[2], a[2])


if __name__ == '__main__':
    unittest.main()
