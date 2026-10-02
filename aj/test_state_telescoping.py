import unittest
from sage.all import QQ,PolynomialRing
from multitelescoping import Problem
from state_telescoping import StateProblem

class StateTelescoping(unittest.TestCase):
    def test_general_state_and_rejection(self):
        R=PolynomialRing(QQ,'V');V=R.gen();L=R.fraction_field()
        p=Problem(R,1,[1],L,[L]);s=StateProblem(p,[[2,0],[0,3]])
        result=s.search_fixed([1],0)
        self.assertEqual(result['flux'],[1,0])
        self.assertTrue(s.verify([1],result['flux']))
        self.assertFalse(s.verify([2],result['flux']))
        self.assertFalse(result['boundaries_certified'])
        self.assertFalse(result['source_state_law_certified'])
        self.assertIsNone(StateProblem(p,[[1,0],[0,1]]).search_fixed([1],0))
        with self.assertRaises(ValueError): s.search_fixed([1],0,[0,1])
        with self.assertRaises(ValueError): StateProblem(p,[[1,0]])

    def test_fixed_52_operator_and_bottom(self):
        from bench.ahat_52_symbolic import setup
        from sage.all import lcm
        s,a,u=setup();q,Q=s.K.ring().gens();V=s.R.gen()
        rel,_=s.p.relative(4);D=V**2*lcm([r.denominator() for r in rel])
        # Omitting V^-2 prevents this flux, even with the same degree budget.
        self.assertIsNone(s.search_fixed(a,5,[D/V**2,D/V**2]))
        r=s.search_fixed(a,5,[D,D]);self.assertIsNotNone(r)
        self.assertEqual(r['matrix_shape'],(19,12))
        self.assertTrue(s.verify(a,r['flux']))
        b0,b1=r['flux'];self.assertEqual(b0(1)+b1(1)*(1+q**2),0)
        bad=list(a);bad[0]+=1
        self.assertFalse(s.verify(bad,r['flux']))

if __name__=='__main__': unittest.main()
