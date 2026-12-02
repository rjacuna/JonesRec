"""A component whose crossings all lie on one edge must retain its full winding."""
from fractions import Fraction as F
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'twobridge'))
from skein2disk import Curve
import graph_bracket as G


class SameEdgeWrapTests(unittest.TestCase):
    def test_classical_disjoint_union_retains_both_component_traces(self):
        # The first loop surrounds the left puncture.  Its two intersections
        # with the second loop are both on the latter's top edge.
        first=Curve([(F(1,2),F(3,5)),(F(8,5),F(13,20)),
                     (F(3,2),F(3)),(F(2,5),F(59,20))],[0]*4)
        second=Curve([(F(1,4),F(1,4)),(F(23,4),F(3,10)),
                      (F(29,5),F(9,5)),(F(1,5),F(7,4))],[1]*4)
        self.assertEqual(G.bracket([first]).subs_t(-1),{(1,0,0):1})
        self.assertEqual(G.bracket([second]).subs_t(-1),{(0,0,1):1})
        self.assertEqual(G.bracket([first,second]).subs_t(-1),{(1,0,1):1})


if __name__=='__main__':
    unittest.main()
