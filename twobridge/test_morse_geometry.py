"""Geometric compiler regressions. Run with Sage's Python."""
from fractions import Fraction as F
import unittest
from unittest.mock import patch
from geometry_certificate import certified_d2,d2
from punctured_fusion import certify_block_straightening,compile_morse,certify_perturbation

class BlockStraighteningTest(unittest.TestCase):
    def test_punctures_form_block(self):
        self.assertEqual(certify_block_straightening([(F(1),F(1)),(F(5),F(1))],F(10)),[0,1])

    def test_contact_on_either_horizontal_edge_is_rejected(self):
        for height in (F(1,4),F(7,4)):
            with self.subTest(height=height):
                with self.assertRaisesRegex(ValueError,'horizontal loop edge'):
                    certify_block_straightening([(F(1,2),height),(F(1),F(1)),(F(5),F(1))],F(0))

    def test_swept_horizontal_edge_contact_is_rejected(self):
        # Both endpoints lie outside, but on opposite sides of the rectangle.
        with self.assertRaisesRegex(ValueError,'horizontal loop edge'):
            certify_block_straightening([(F(-1),F(1,4)),(F(1),F(1)),(F(5),F(1))],F(10))

    def test_horizontal_edge_points_staying_outside_are_allowed(self):
        self.assertEqual(certify_block_straightening(
            [(F(-10),F(1,4)),(F(1),F(1)),(F(5),F(1)),(F(20),F(7,4))],F(1)),[1,2])

    def test_noncontiguous_block_is_rejected(self):
        with self.assertRaisesRegex(ValueError,'contiguous block'):
            certify_block_straightening([(F(1),F(1)),(F(3),F(2)),(F(5),F(1))],F(0))

    def test_empty_block_is_rejected_explicitly(self):
        with self.assertRaisesRegex(ValueError,'contiguous block'):
            certify_block_straightening([],F(0))

    def test_compiler_rejects_valid_polygon_touching_loop_boundary(self):
        polygon=[(F(1,2),F(1,4),F(1,5)),(F(3,5),F(1,4),F(1,5)),
                 (F(3,5),F(1,4),F(4,5)),(F(1,2),F(1,4),F(4,5))]
        with self.assertRaisesRegex(ValueError,'horizontal loop edge'):
            compile_morse([polygon],loop_slice=F(1,2))

    def test_compiler_keeps_disjoint_block(self):
        polygon=[(F(1,2),F(1,2),F(1,5)),(F(3,5),F(1,2),F(1,5)),
                 (F(3,5),F(1,2),F(4,5)),(F(1,2),F(1,2),F(4,5))]
        result=compile_morse([polygon],loop_slice=F(1,2))
        self.assertTrue(result['geometric_perturbation_certified'])
        self.assertEqual([x for x in result['instructions'] if x[0]=='block_loop'],
                         [['block_loop',0,4]])

class GenericProjectionIntegrationTest(unittest.TestCase):
    def setUp(self):
        # Exercise the compiler's mandatory admission checks on prescribed
        # output geometry. Perturbation has its own separation tests below;
        # these tests must not depend on inverting a particular jitter rule.
        identity = patch('vertex_perturbation.sweep_vertex',
                         side_effect=lambda point, *args: tuple(map(F, point)))
        identity.start()
        self.addCleanup(identity.stop)

    @staticmethod
    def coordinates(curves):
        return [[tuple(map(F, point)) for point in curve] for curve in curves]

    def test_valid_projection_is_certified(self):
        result=compile_morse(self.coordinates([[(2,0,0),(4,0,2),(3,0,3)]]))
        self.assertEqual(result['instructions'],[['cup',1,0],['cap',1]])
        self.assertTrue(result['geometric_projection_certified'])
        self.assertTrue(result['projection_genericity_certificate']['certified'])

    def test_horizontal_guard_is_independent_of_perturbation_certification(self):
        curves=self.coordinates([[(2,0,0),(4,0,0),(3,0,3)]])
        for certify in (True,False):
            with self.subTest(certify=certify):
                with self.assertRaisesRegex(ValueError,'horizontal projected edge'):
                    compile_morse(curves,certify=certify)

    def test_overlap_guard_rejects_spatially_embedded_triangle(self):
        curves=self.coordinates([[(2,0,0),(4,0,2),(3,1,1)]])
        with self.assertRaisesRegex(ValueError,'collinear projected edge overlap'):
            compile_morse(curves)

    def test_puncture_vertex_guard(self):
        curves=self.coordinates([[(1,0,0),(3,0,2),(2,0,4)]])
        with self.assertRaisesRegex(ValueError,'vertex-on-edge'):
            compile_morse(curves)

    def test_puncture_crossings_survive_full_compiler(self):
        curves=self.coordinates([[(0,0,0),(2,0,4),(0,0,6)]])
        result=compile_morse(curves)
        self.assertEqual(sum(i[0]=='crossing' for i in result['instructions']),2)
        self.assertEqual(result['projection_genericity_certificate']['crossings'],2)

class PerturbationTest(unittest.TestCase):
    def test_punctures_are_checked_above_unit_slab(self):
        eps=F(1,10**8)
        original=[[(F(0),F(0),F(2)),(1-eps,F(0),F(2)),
                   (1-eps,F(2),F(2)),(F(0),F(2),F(2))]]
        moved=[[(x+2*eps,y,z) for x,y,z in original[0]]]
        with self.assertRaisesRegex(ValueError,'joint perturbation separation'):
            certify_perturbation(original,moved,F(0))

    def test_safe_perturbation_outside_unit_slab(self):
        eps=F(1,10**8)
        original=[[(F(0),F(0),F(2)),(F(9,10),F(0),F(2)),
                   (F(9,10),F(2),F(2)),(F(0),F(2),F(2))]]
        moved=[[(x+2*eps,y,z) for x,y,z in original[0]]]
        self.assertTrue(certify_perturbation(original,moved,F(0))['certified'])

class SegmentDistanceTest(unittest.TestCase):
    def test_exact_minima_include_parallel_and_interior(self):
        cases=[
            (((0,0,0),(1,0,0),(0,2,0),(1,2,0)),F(4)),
            (((0,0,0),(1,0,0),(2,1,0),(2,2,0)),F(2)),
            (((-1,0,0),(1,0,0),(0,-1,1),(0,1,1)),F(1)),
            (((-1,0,0),(1,0,0),(0,-1,0),(0,1,0)),F(0)),
        ]
        for raw,expected in cases:
            points=tuple(tuple(F(x) for x in p) for p in raw)
            with self.subTest(points=points):
                self.assertEqual(certified_d2(*points),expected)
                self.assertEqual(d2(*points),expected)

    def test_bad_closest_point_witness_is_rejected(self):
        with patch('geometry_certificate.closest_segment_parameters',return_value=(F(0),F(0),F(10))):
            with self.assertRaisesRegex(ValueError,'optimality certificate'):
                certified_d2((F(-1),F(0),F(0)),(F(1),F(0),F(0)),
                             (F(0),F(-1),F(1)),(F(0),F(1),F(1)))

    def test_inflated_distance_with_valid_parameters_is_rejected(self):
        with patch('geometry_certificate.closest_segment_parameters',return_value=(F(1,2),F(1,2),F(100))):
            with self.assertRaisesRegex(ValueError,'does not match'):
                certified_d2((F(-1),F(0),F(0)),(F(1),F(0),F(0)),
                             (F(0),F(-1),F(1)),(F(0),F(1),F(1)))

if __name__=='__main__':
    unittest.main()
