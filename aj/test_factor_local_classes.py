"""Local class bookkeeping checks, independent of saved knot artifacts."""
import unittest
from sage.all import QQ, PolynomialRing
from factor_local_classes import qlog, submultisets, enumerate_candidates


class LocalClassTests(unittest.TestCase):
    def setUp(self):
        self.x = PolynomialRing(QQ, 'Q').gen()

    def test_exact_q_power_including_composite_base(self):
        self.assertEqual(qlog(4, QQ(1)/64), -3)
        self.assertIsNone(qlog(4, 2))
        self.assertIsNone(qlog(2, -4))
        for g in [0, 1, -2, QQ(3)/2]:
            with self.assertRaises(ValueError):
                qlog(g, 1)

    def test_quadratic_degree_counts(self):
        roots = [(0, self.x**2+1, 1), (0, self.x-1, 2)]
        self.assertEqual(set(submultisets(roots, 2)), {(1, 0), (0, 2)})

    def test_empty_orbit_family_and_incompatible_q_power(self):
        loc = dict(g=2, n=2, roots0=[(0, self.x-1, 1)],
                   rootsoo=[(0, self.x-3, 1)], orbits={})
        candidates, stats = enumerate_candidates(loc, 1)
        self.assertEqual(candidates, [])
        self.assertEqual(stats['growth_vectors'], 1)
        loc['rootsoo'] = [(0, self.x-4, 1)]
        candidates, _ = enumerate_candidates(loc, 1)
        self.assertEqual(candidates[0]['d'], 2)

    def test_signed_growth_is_not_pruned_to_zero(self):
        loc = dict(g=2, n=2, roots0=[(0, self.x-1, 1)],
                   rootsoo=[(1, self.x-1, 1)], orbits={self.x-1: dict(
                       deg=1, rho=QQ(1), o=dict(a=0,b=0),
                       div={1: dict(lo=0,hi=1,dL={},dR={})})})
        candidates, stats = enumerate_candidates(loc, 1)
        self.assertEqual(stats['growth_vectors'], 2)
        self.assertEqual([c['growth'] for c in candidates], [(1,)])

    def test_negative_degree_needs_polynomiality_before_rejection(self):
        loc = dict(g=2,n=2,roots0=[(0,self.x-4,1)],
                   rootsoo=[(0,self.x-1,1)],orbits={})
        self.assertEqual(enumerate_candidates(loc,1)[0],[])
        fq,_ = enumerate_candidates(loc,1,require_nonnegative_degree=False)
        self.assertEqual(len(fq),1)
        self.assertEqual(fq[0]['d'],-2)

    def test_edge_factor_scaling_preserves_class(self):
        loc = dict(g=2,n=2,roots0=[(0,7*(self.x-1),1)],
                   rootsoo=[(0,3*(self.x-4),1)],orbits={})
        candidates,_ = enumerate_candidates(loc,1)
        self.assertEqual(len(candidates),1)
        self.assertEqual(candidates[0]['phi0'],1)
        self.assertEqual(candidates[0]['d'],2)


if __name__ == '__main__':
    unittest.main()
