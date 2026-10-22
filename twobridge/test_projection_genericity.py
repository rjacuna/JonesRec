"""Pure exact regressions for generic projection admission (no Sage needed)."""
from fractions import Fraction as F
import unittest
from projection_genericity import compile_generic_events

class GenericProjectionTest(unittest.TestCase):
    def test_simple_triangle_and_certificate(self):
        segments, events, certificate = compile_generic_events([
            [(2,0,0),(4,0,2),(3,0,3)]])
        self.assertEqual([e[1] for e in events], ['cup','vertex','cap'])
        self.assertEqual(len(segments), 5)
        self.assertEqual(certificate['pairs_checked'], 10)
        self.assertTrue(certificate['certified'])

    def test_horizontal_edge_rejected(self):
        with self.assertRaisesRegex(ValueError, 'horizontal projected edge'):
            compile_generic_events([[(2,0,0),(4,0,0),(3,0,3)]])

    def test_projected_overlap_despite_spatial_separation_rejected(self):
        with self.assertRaisesRegex(ValueError, 'collinear projected edge overlap'):
            compile_generic_events([[(2,0,0),(4,0,2),(3,1,1)]])

    def test_disjoint_parallel_edges_allowed(self):
        _, _, certificate = compile_generic_events([
            [(2,0,0),(3,0,2),(2,0,4)],
            [(F(7,2),2,5),(F(9,2),2,7),(F(7,2),2,9)]])
        self.assertTrue(certificate['certified'])

    def test_collinear_continuation_at_shared_vertex_allowed(self):
        _, events, _ = compile_generic_events([
            [(2,0,0),(F(5,2),0,1),(3,0,2),(4,0,5)]])
        self.assertEqual([e[1] for e in events], ['cup','vertex','vertex','cap'])

    def test_vertex_on_unrelated_edge_rejected(self):
        with self.assertRaisesRegex(ValueError, 'vertex-on-edge'):
            compile_generic_events([
                [(2,0,0),(4,0,4),(2,0,6)],
                [(3,2,2),(4,2,7),(3,2,8)]])

    def test_vertex_on_puncture_rejected(self):
        with self.assertRaisesRegex(ValueError, 'vertex-on-edge'):
            compile_generic_events([[(1,0,0),(3,0,2),(2,0,4)]])

    def test_puncture_crossings_retained(self):
        _, events, certificate = compile_generic_events([[(0,0,0),(2,0,4),(0,0,6)]])
        crossings = [e for e in events if e[1]=='crossing']
        self.assertEqual(len(crossings), 2)
        self.assertTrue(all((-1,0) in e[2:4] for e in crossings))
        self.assertEqual(certificate['crossings'], 2)

    def test_transverse_spatial_collision_rejected(self):
        with self.assertRaisesRegex(ValueError, 'non-generic overcrossing'):
            compile_generic_events([[(2,0,0),(4,0,4),(2,0,5),(4,0,1)]])

    def test_transverse_crossing_preserves_overpass(self):
        _, events, _ = compile_generic_events([[(2,0,0),(4,0,4),(2,2,5),(4,2,1)]])
        crossings = [e for e in events if e[1]=='crossing']
        self.assertEqual(len(crossings), 1)
        self.assertEqual(crossings[0][4], (0,2))

    def test_triple_crossing_rejected(self):
        with self.assertRaisesRegex(ValueError, 'coincident Morse events'):
            compile_generic_events([
                [(2,0,-1),(4,0,1),(F(22,5),0,7)],
                [(4,2,-2),(2,2,2),(F(11,5),2,8)],
                [(3,4,-3),(3,4,3),(F(37,10),4,9)]])

    def test_distinct_vertices_at_same_height_rejected(self):
        with self.assertRaisesRegex(ValueError, 'coincident Morse vertex heights'):
            compile_generic_events([[(2,0,0),(3,0,1),(4,0,0),(3,0,-1)]])

    def test_empty_and_short_polygons_rejected(self):
        for points in ([], [[]], [[(0,0,0),(1,0,1)]]):
            with self.subTest(points=points):
                with self.assertRaisesRegex(ValueError, 'at least three'):
                    compile_generic_events(points)

if __name__ == '__main__':
    unittest.main()
