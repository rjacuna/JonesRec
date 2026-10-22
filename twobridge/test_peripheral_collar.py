"""Whole-strip collar checks, not just endpoint-polygon separation."""
from fractions import Fraction as F
from itertools import combinations
import random
import unittest

from geometry_certificate import certified_d2
from le_geometry import knot,shrunk,peripheral_with_certificate,require_disjoint_polygons
from peripheral_collar import radial_collar,isolated_closing_prism,_integer_distance,_separating_axis


class CollarTest(unittest.TestCase):
    def test_integer_minimum_matches_rational_kkt_checker(self):
        rng=random.Random(20261021)
        for _ in range(200):
            points=[tuple(rng.randrange(-3,4) for _ in range(3)) for _ in range(4)]
            if points[0]==points[1] or points[2]==points[3]:
                continue
            n,d=_integer_distance(*points)
            self.assertEqual(F(n,d),certified_d2(*points))
            for bound in (F(0),F(1,100),F(1),F(10)):
                if _separating_axis(*points,bound):
                    self.assertGreater(F(n,d),bound)

    def test_same_obstruction_family_is_repaired(self):
        points,_=knot(17,1)
        old=shrunk(points,F(1,10))
        self.assertEqual(old[19],(1,1,F(19,20)))
        with self.assertRaisesRegex(ValueError,'intersect or touch'):
            require_disjoint_polygons(points,old)
        moved,initial,certificate=peripheral_with_certificate(points,0,max_epsilon=F(1,10))
        collar=certificate['radial_annulus']
        self.assertLess(F(collar['epsilon']),F(1,10))
        self.assertTrue(collar['whole_radial_annulus_embedded'])
        self.assertTrue(collar['independent_radial_depths_checked'])
        self.assertTrue(certificate['meridional_patch']['isolated_open_height_prism'])
        self.assertEqual(certificate['verified_final_linking'],0)
        self.assertFalse(certificate['evaluation_framing_identified'])
        require_disjoint_polygons(points,moved)

    def test_adaptive_width_against_independent_all_pairs_rational_check(self):
        # Do not reuse the BVH, integer distance routine, or axis shortcut.
        points,_=knot(17,1)
        _,cert=radial_collar(points,max_epsilon=F(1,10),center=(3,1,F(1,2)))
        bound=4*F(cert['maximum_L1_displacement'])**2
        n=len(points)
        for i,j in combinations(range(n),2):
            if (i-j)%n in (1,n-1):
                continue
            a,b=points[i],points[(i+1)%n]
            c,d=points[j],points[(j+1)%n]
            lower=sum(max(F(0),min(a[k],b[k])-max(c[k],d[k]),
                          min(c[k],d[k])-max(a[k],b[k]))**2 for k in range(3))
            if lower<=bound:
                self.assertGreater(certified_d2(a,b,c,d),bound)

    def test_legal_planar_corner_and_distinct_depths(self):
        points=[(0,0,0),(2,0,0),(0,2,0)]
        moved,cert=radial_collar(points,center=(F(1,2),F(1,2),0))
        self.assertEqual(cert['coplanar_opposite_side_corners'],3)
        require_disjoint_polygons(points,moved)

    def test_outward_planar_fold_rejected(self):
        points=[(0,0,0),(1,1,0),(1,0,0)]
        with self.assertRaisesRegex(ValueError,'adjacent radial faces overlap'):
            radial_collar(points,center=(0,1,0))

    def test_center_on_edge_line_rejected(self):
        with self.assertRaisesRegex(ValueError,'tangent to edge'):
            radial_collar([(0,0,0),(2,0,0),(0,2,0)],center=(1,0,0))

    def test_center_selection_handles_planar_fold(self):
        _,cert=radial_collar([(0,0,0),(1,1,0),(1,0,0)])
        self.assertEqual(cert['local_corner_checks'],3)

    def test_self_intersecting_source_rejected(self):
        with self.assertRaisesRegex(ValueError,'nonadjacent polygon edges intersect'):
            radial_collar([(0,0,0),(2,2,0),(0,2,0),(2,0,0)],center=(0,0,1))

    def test_overlapping_adjacent_source_rejected(self):
        with self.assertRaisesRegex(ValueError,'overlapping adjacent'):
            radial_collar([(0,0,0),(2,0,0),(1,0,0),(1,1,0)])

    def test_prism_certificate_not_inferred_from_linking(self):
        with self.assertRaisesRegex(ValueError,'oriented left vertical'):
            isolated_closing_prism([(0,0,0),(2,0,0),(0,2,0)],
                                  [(0,0,1),(2,0,1),(0,2,1)])

    def test_legacy_small_knot_widths_and_both_slopes(self):
        for p,m in [(3,1),(5,3),(13,5),(27,17)]:
            points,_=knot(p,m)
            moved,cert=radial_collar(points,center=(F(3),F(1),F(1,2)))
            self.assertEqual(moved,shrunk(points))
            for slope in (0,1):
                _,_,c=peripheral_with_certificate(points,slope)
                self.assertEqual(c['verified_final_linking'],slope)
                self.assertEqual(F(c['radial_annulus']['epsilon']),F(1,1000))


if __name__=='__main__':
    unittest.main()
