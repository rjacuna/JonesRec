"""Exact regression tests for the fixed-shrink collision (plain Python)."""
from fractions import Fraction as F
import unittest
from unittest.mock import patch

import le_geometry as G


class PeripheralSeparationTest(unittest.TestCase):
    def test_closed_segment_contacts(self):
        first=[(0,0,0),(2,0,0),(0,-2,0)]
        cases={
            'vertex_on_edge':[(1,0,0),(1,1,0),(2,1,0)],
            'interior_crossing':[(1,-1,0),(1,1,0),(3,1,0)],
            'shared_endpoint':[(2,0,0),(3,0,0),(3,1,0)],
            'collinear_overlap':[(1,0,0),(3,0,0),(3,1,0)],
        }
        for name,second in cases.items():
            with self.subTest(name=name):
                with self.assertRaisesRegex(ValueError,'polygons intersect or touch'):
                    G.require_disjoint_polygons(first,second)

    def test_projection_overlap_is_not_spatial_contact(self):
        first=[(0,0,0),(2,0,0),(0,2,0)]
        second=[(0,0,1),(2,0,1),(0,2,1)]
        G.require_disjoint_polygons(first,second)
        self.assertEqual(G.linking(first,second),0)

    def test_rational_gap_has_no_float_tolerance(self):
        gap=F(1,10**50)
        first=[(0,0,0),(2,0,0),(0,2,0)]
        G.require_disjoint_polygons(first,[(x,y,gap) for x,y,z in first])

    def test_degenerate_input_rejected(self):
        with self.assertRaisesRegex(ValueError,'degenerate'):
            G.require_disjoint_polygons([(0,0,0),(0,0,0),(1,0,0)],
                                        [(0,0,1),(1,0,1),(0,1,1)])

    def test_existing_small_presentations_unchanged_and_checked_twice(self):
        for p,m in [(3,1),(5,3),(13,5),(27,17)]:
            points,_=G.knot(p,m)
            for slope in (0,1):
                with self.subTest(p=p,m=m,slope=slope):
                    # For these inputs the certified width retains the
                    # historical 1/1000 homothety. No geometry changes.
                    def old_shrink(k,**kwargs):
                        return G.shrunk(k),{}
                    with patch('peripheral_collar.radial_collar',side_effect=old_shrink):
                        old=G.peripheral_from_knot(points,slope)
                    with patch.object(G,'require_disjoint_polygons',
                                      wraps=G.require_disjoint_polygons) as gate:
                        actual=G.peripheral_from_knot(points,slope)
                        self.assertEqual(gate.call_count,2)
                    self.assertEqual(actual,old)
                    self.assertEqual(G.linking(points,actual[0]),slope)


if __name__=='__main__':
    unittest.main()
