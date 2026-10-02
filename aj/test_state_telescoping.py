import unittest
from sage.all import QQ,PolynomialRing
from multitelescoping import Problem
from state_telescoping import StateProblem
from color_state_telescoping import ColorStateProblem

class StateTelescoping(unittest.TestCase):
    def test_noncommuting_color_shifts(self):
        from sage.all import matrix, vector
        B=PolynomialRing(QQ,'N');N=B.gen();K=B.fraction_field()
        R=PolynomialRing(K,'V');L=R.fraction_field()
        def advance(f):
            def poly(p):
                return R({e:K(c.numerator()(2*N))/c.denominator()(2*N)
                          for e,c in p.dict().items()})
            f=L(f)
            return L(poly(f.numerator()))/poly(f.denominator())
        p=Problem(R,N+1,[1],advance,[L])
        s=ColorStateProblem(p,matrix.identity(L,2),[[1,N],[1,0]])
        coefficients=[2,-3,5,7]
        target,_=s.target(coefficients)
        def evaluate(f,n):
            f=L(f)
            def poly(p):
                return sum(QQ(c.numerator()(n))/c.denominator()(n)
                           for e,c in p.dict().items())
            return poly(f.numerator())/poly(f.denominator())
        # Evaluate the state directly at successive colors.  The matrices
        # depend on color and do not commute; reversing their order fails.
        state=vector(QQ,[2,5]);n=QQ(3);weight=QQ(1);expected=QQ(0)
        for c in coefficients:
            expected+=c*weight*state[0]
            state=matrix(QQ,[[1,n],[1,0]])*state
            weight*=n+1
            n*=2
        actual=vector(QQ,[evaluate(x,3) for x in target])*vector(QQ,[2,5])
        self.assertEqual(actual,expected)
        top=s.backward_reference(3)
        transported,_=top.target(coefficients)
        higher_state=vector(QQ,[2,5]);higher_weight=QQ(1);n=QQ(3)
        for _ in range(3):
            higher_state=matrix(QQ,[[1,n],[1,0]])*higher_state
            higher_weight*=n+1
            n*=2
        actual=higher_weight*vector(QQ,[evaluate(x,3) for x in transported])*higher_state
        self.assertEqual(actual,expected)
        with self.assertRaises(ValueError): s.backward_reference(-1)
        with self.assertRaises(ValueError): s.backward_reference(1).target(coefficients)

    def test_general_state_and_rejection(self):
        R=PolynomialRing(QQ,'V');V=R.gen();L=R.fraction_field()
        p=Problem(R,1,[1],L,[L]);s=StateProblem(p,[[2,0],[0,3]])
        result=s.search_fixed([1],0)
        self.assertEqual(result['flux'],[1,0])
        self.assertTrue(s.verify([1],result['flux']))
        self.assertTrue(s.verify([1],s.search_fixed([1],0,linear_solver='singular')['flux']))
        self.assertFalse(s.verify([2],result['flux']))
        self.assertFalse(result['boundaries_certified'])
        self.assertFalse(result['source_state_law_certified'])
        self.assertIsNone(StateProblem(p,[[1,0],[0,1]]).search_fixed([1],0))
        self.assertIsNone(StateProblem(p,[[1,0],[0,1]]).search_fixed([1],0,linear_solver='singular'))
        with self.assertRaises(ValueError): s.search_fixed([1],0,[0,1])
        with self.assertRaises(ValueError): StateProblem(p,[[1,0]])
        with self.assertRaises(ValueError): s.search_fixed([1],0,monomial_step=0)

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
