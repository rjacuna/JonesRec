import copy
import json
import unittest
from fractions import Fraction as F
from unittest.mock import patch

from production_geometry import ProductionGeometry, freeze
from slide_geometry import xyz, xyz_with_witness


class SharedGeometryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.geometry = ProductionGeometry.construct(5,3)

    def test_exact_binding_and_serialization(self):
        g = self.geometry
        self.assertTrue(g.check_binding())
        json.dumps(g.witness())
        self.assertEqual(g.right[-2:],g.left[-2:][::-1])

    def test_source_mismatch_rejected(self):
        g = copy.deepcopy(self.geometry)
        g.slide_certificate['construction']['connector'][0]=(F(0),F(0),F(0))
        with self.assertRaisesRegex(ValueError,'connector mismatch'):
            g.check_binding()

    def test_evaluator_gets_same_operands(self):
        g = self.geometry
        seen = []
        def compile_(curves,**kwargs):
            seen.append(curves[0])
            return {'writhes':[7]}
        with patch('punctured_fusion.compile_morse',side_effect=compile_), \
             patch('le_geometry.as_curve',side_effect=lambda p:p), \
             patch('production_geometry.as_curve',side_effect=lambda p:p), \
             patch('u_support.writhe',return_value=11):
            result=g.compile_sources()
        self.assertEqual(seen,[g.u,g.v,g.left,g.right])
        self.assertTrue(all(d['framing']==4 for d in result['designs'].values()))

    def test_subdivision_witness_covers_corner(self):
        path=[(F(1),F(1)),(F(5),F(4))]
        points,witness=xyz_with_witness(path,F(1,100))
        self.assertEqual(points,xyz(path,F(1,100)))
        self.assertEqual(witness,[(0,F(0)),(0,F(1,3)),(0,F(2,3)),(0,F(1))])


if __name__=='__main__':
    unittest.main()
