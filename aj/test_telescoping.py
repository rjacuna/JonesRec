"""Boundary-aware rational telescoping: algebra and finite-sum checks."""
import unittest
from telescoping import *


def term(n, k):
    t = K(1)
    for j in range(1,k+1):
        t *= K(q)**n + K(q)**(-n) - K(q)**j - K(q)**(-j)
    return t


def value(n):
    return sum(term(n,k) for k in range(n))


def specialize(f,n,k=0):
    f = flatten(f)
    return K(f.numerator()(q,q**n,q**k)) / K(f.denominator()(q,q**n,q**k))


class Telescoping(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rn, cls.rk = figure_eight_ratios()
        cls.result = search(cls.rn,cls.rk,2,2)
        assert cls.result is not None

    def test_ratios_and_moving_support(self):
        # Includes k=N where the unshifted term vanishes: anchor is essential.
        rel,rho = anchored_ratios(self.rn,self.rk,2)
        for n in range(1,5):
            for k in range(n+3):
                for i in range(3):
                    self.assertEqual(term(n+i,k),specialize(rel[i],n,k)*term(n+2,k))
                self.assertEqual(term(n+2,k+1),specialize(rho,n,k)*term(n+2,k))

    def test_inhomogeneous_boundary_and_homogenization(self):
        a,b = self.result['coefficients'],self.result['certificate']
        h = -K(b(1))  # t(N+2,0)=1; upper endpoint is zero
        self.assertNotEqual(h,0)
        p = homogenize(a,h)
        for n in range(1,6):
            self.assertEqual(specialize(b,n,n+2)*term(n+2,n+2),0)
            self.assertEqual(sum(specialize(c,n)*value(n+i) for i,c in enumerate(a)),specialize(h,n))
            self.assertEqual(sum(specialize(c,n)*value(n+i) for i,c in enumerate(p)),0)

    def test_corruption_rejected(self):
        r = self.result
        bad = list(r['coefficients']); bad[0] += 1
        self.assertFalse(verify(r['relative'],r['rho'],bad,r['certificate']))
        self.assertFalse(verify(r['relative'],r['rho'],r['coefficients'],r['certificate']+1))
        with self.assertRaises(ValueError):
            anchored_ratios(self.rn,self.rk+1,2)

    def test_failed_ansatz_is_not_nonexistence(self):
        self.assertIsNone(search(self.rn,self.rk,1,2))

if __name__ == '__main__':
    unittest.main()
