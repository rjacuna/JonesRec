import unittest
from sage.all import PolynomialRing,QQ,matrix
from multitelescoping import Problem,fraction_free_kernel,triangular_certificate_kernel,restore_gauge

class MultiTelescoping(unittest.TestCase):
    def setUp(self):
        self.B=PolynomialRing(QQ,names=('q','Q'));q,Q=self.B.gens()
        self.K=self.B.fraction_field();self.R=PolynomialRing(self.K,names=('V','W'))
        V,W=self.R.gens();L=self.R.fraction_field()
        def sn(f):
            def shiftpoly(p):
                return self.R({e:self.K(c.numerator()(q,q*Q))/c.denominator()(q,q*Q) for e,c in p.dict().items()})
            return L(shiftpoly(f.numerator()))/shiftpoly(f.denominator())
        def sk(i):
            def shift(f):
                xs=[V,W];xs[i]*=q
                return L(f.numerator()(*xs))/f.denominator()(*xs)
            return shift
        self.p=Problem(self.R,Q,[q,q**2],sn,[sk(0),sk(1)])
    def test_two_certificates(self):
        result=self.p.search(0,0)
        self.assertIsNotNone(result)
        self.assertEqual(len(result['certificates']),2)
        self.assertTrue(self.p.verify(result['coefficients'],result['certificates']))
        self.assertFalse(result['boundaries_certified'])
        bad=list(result['coefficients']);bad[0]+=1
        self.assertFalse(self.p.verify(bad,result['certificates']))
    def test_fixed_operator_flux_and_independent_check(self):
        result=self.p.search_fixed([1],0)
        self.assertIsNotNone(result)
        self.assertEqual(result['coefficients'],[1])
        self.assertTrue(self.p.verify([1],result['certificates']))
        self.assertFalse(result['boundaries_certified'])
        self.assertFalse(self.p.verify([2],result['certificates']))

    def test_fixed_operator_zero_and_failed_ansatz(self):
        q,Q=self.B.gens()
        p=Problem(self.R,Q,[1,1],self.p.sn,self.p.sk)
        result=p.search_fixed([Q,-1],0)
        self.assertTrue(result['pointwise_interior_zero'])
        self.assertTrue(p.verify([Q,-1],result['certificates']))
        self.assertFalse(result['boundaries_certified'])
        self.assertIsNone(p.search_fixed([Q,-2],0))
        for coefficients in ([],[0],[self.R.gen(0)]):
            with self.assertRaises(ValueError): p.search_fixed(coefficients,0)

    def test_bad_dimensions(self):
        self.assertFalse(self.p.verify([1],[1]))

    def test_probe_separates_certificate_only_kernel(self):
        r=self.p.probe(0,0,{'q':2,'Q':3},8388593)
        self.assertEqual(r['kernel_dimension'],2)
        self.assertEqual(r['certificate_only_dimension'],1)
        self.assertEqual(r['telescoper_projection_dimension'],1)
        self.assertFalse(r['generic_nonexistence_certified'])
        self.assertIsNotNone(r['witness'])
        self.assertEqual(r['witness']['telescoper_coefficients'],[1])
        # At q=1 the difference columns vanish: projection dimension can drop.
        special=self.p.probe(0,0,{'q':1,'Q':3},8388593)
        self.assertEqual(special['telescoper_projection_dimension'],0)
        self.assertFalse(special['generic_nonexistence_certified'])

    def test_probe_rejects_missing_parameters_and_poles(self):
        with self.assertRaises(ValueError): self.p.probe(0,0,{'q':2},8388593)
        with self.assertRaises(ValueError):
            self.p.probe(1,0,{'q':2,'Q':0},8388593)

    def test_fraction_free_kernel_permutations(self):
        q,Q=self.B.gens();K=self.K
        M=matrix(K,[[0,1/(q+1),Q/(q+1)],
                    [0,q,q*Q],[q,0,1],[0,0,0]])
        rows=fraction_free_kernel(M)
        self.assertEqual(len(rows),1)
        self.assertEqual(matrix(K,rows).row_space(),M.right_kernel())
        r=self.p.search(0,0,kernel_method='bareiss')
        self.assertTrue(self.p.verify(r['coefficients'],r['certificates']))

    def test_triangular_certificate_kernel(self):
        q,Q=self.B.gens();K=self.K
        M=matrix(K,[[1,Q,2,0],[0,1,q,3],[Q,0,1,2]])
        rows=triangular_certificate_kernel(M,2)
        self.assertEqual(matrix(K,rows).row_space(),M.right_kernel())
        with self.assertRaises(ValueError):
            triangular_certificate_kernel(matrix(K,[[1,1,1]]),1)

    def test_generic_gauge_transport(self):
        reduced=Problem(self.R,1,self.p.rk,self.p.sn,self.p.sk)
        result={'coefficients':[1,-1],'certificates':[reduced.L(0),reduced.L(0)]}
        restored=restore_gauge(self.p,reduced,result,self.p.L)
        self.assertEqual(restored['coefficients'],[self.K(self.B.gen(1)),-1])
        self.assertTrue(self.p.verify(restored['coefficients'],restored['certificates']))
        # Sage uses a different polynomial implementation for one variable.
        R=PolynomialRing(self.K,'V');L=R.fraction_field()
        original=Problem(R,self.K(self.B.gen(1)),[1],L,[L])
        reduced=Problem(R,1,[1],L,[L])
        restored=restore_gauge(original,reduced,
            {'coefficients':[1,-1],'certificates':[L(0)]},L)
        self.assertEqual(restored['coefficients'],[self.K(self.B.gen(1)),-1])
        self.assertEqual(sum(original.identity_terms(restored['coefficients'],
                                                    restored['certificates'])),0)
        with self.assertRaises(ValueError): original.identity_terms([1],[L(0)])

if __name__=='__main__': unittest.main()
