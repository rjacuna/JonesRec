"""Sage tests for bounded rational interpolation and held-out verification."""
import unittest
from factor_lift_sample import rational_fit, fit_cofactor_samples


class CofactorInterpolationTests(unittest.TestCase):
    prime=1073754191

    def test_known_rational_function(self):
        p=self.prime
        samples=[(x,(x**10+7)*pow((x**9+3)%p,-1,p)%p) for x in range(2,25)]
        r=rational_fit(samples[:21],samples[21:],p)
        self.assertEqual(r['status'],'samples_passed_not_symbolic')
        self.assertEqual(r['numerator_degree'],10)
        self.assertEqual(r['denominator_degree'],9)

    def test_generic_training_fit_fails_heldout(self):
        p=self.prime
        samples=[(x,pow(x,12,p)) for x in range(2,25)]
        r=rational_fit(samples[:21],samples[21:],p)
        self.assertEqual(r['status'],'heldout_failed')
        self.assertEqual(r['parameter_dimension'],1)

    def test_constant_and_zero_remove_redundant_denominators(self):
        for c in [0,7]:
            r=rational_fit([(x,c) for x in range(2,23)],[(23,c),(24,c)],self.prime)
            self.assertEqual(r['status'],'samples_passed_not_symbolic')
            self.assertEqual(r['denominator_degree'],0)

    def test_fixed_normalization(self):
        p=self.prime
        samples=[]
        for x in range(2,25):
            scale=(x**3+1)%p
            polys=[[scale,scale*x%p],[scale*(x+1)%p,scale*pow(x,-1,p)%p],[scale*7%p,scale]]
            samples.append(dict(q_sample=x,primitive_quotient_coefficients=[
                dict(terms=list(enumerate(poly))) for poly in polys]))
        r=fit_cofactor_samples(samples,p,normalization=(2,1))
        self.assertEqual(r['coefficients'],6)
        self.assertEqual(r['passed'],6)
        self.assertEqual(r['failed'],0)

    def test_vanishing_normalization_rejected(self):
        with self.assertRaises(ValueError):
            fit_cofactor_samples([dict(q_sample=2,primitive_quotient_coefficients=[dict(terms=[])]*3)],
                                 self.prime,normalization=(2,0))


if __name__=='__main__':unittest.main()
