"""Topology tests for the compact Gram pairing; no knot evaluation."""
import unittest
from math import comb
from compress import arc_arrays,loop_signature,A

class GramTests(unittest.TestCase):
    def test_agrees_with_graph_gluing(self):
        matchings=[((-16,-12,0,0),(-8,-4,0,0)),
                   ((-16,-4,0,0),(-12,-8,0,0)),
                   ((-16,-4,1,1),(-12,-8,0,0)),
                   ((-16,-4,1,0),(-12,-8,0,0))]
        for left in matchings:
            for right in matchings:
                n,a,b=loop_signature(arc_arrays(left,4),arc_arrays(right,4))
                expected={(2*n-4*k,a,0,b):(-1)**n*comb(n,k) for k in range(n+1)}
                boundary,actual=A.glue(left,right,[-4,-8,-12,-16],[-4,-8,-12,-16],{})
                self.assertEqual(boundary,());self.assertEqual(actual,expected)

if __name__=='__main__':unittest.main()
