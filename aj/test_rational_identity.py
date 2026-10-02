"""Generic rational algebra exports; optional kernel acceptance/rejection controls.

sage -python aj/test_rational_identity.py [--lean]
"""
import sys
import unittest
import subprocess
import tempfile
from pathlib import Path
from sage.all import PolynomialRing, QQ
from rational_identity import lean_identity, flatten_terms

CHECK_LEAN = '--lean' in sys.argv
if CHECK_LEAN:
    sys.argv.remove('--lean')
ROOT = Path(__file__).resolve().parents[1]


class RationalIdentity(unittest.TestCase):
    def test_parameter_tower(self):
        B=PolynomialRing(QQ,names=['q','Q']); K=B.fraction_field();q,Q=K.gens()
        R=PolynomialRing(K,names=['V','W']);L=R.fraction_field();V,W=L.gens()
        terms=[L(1)/(Q-V),L(1)/(V-W),-(Q-W)/((Q-V)*(V-W))]
        flat=flatten_terms(terms)
        self.assertEqual(sum(flat),0)
        self.assertEqual(flat[0].parent().ring().variable_names(),('q','Q','V','W'))
        fq,fQ,fV,fW=flat[0].parent().gens()
        self.assertEqual(flat[0],1/(fQ-fV))
        self.assertEqual(flatten_terms([L(q)*terms[0]])[0],fq/(fQ-fV))

    def test_univariate(self):
        S = PolynomialRing(QQ, 'Q'); L = S.fraction_field(); Q = L.gen()
        source = lean_identity([1/(Q-1), -1/(Q-1)])
        self.assertIn('theorem algebra (x0 : K)', source)
        self.assertNotIn('x1', source)

    def test_zero_terms(self):
        S = PolynomialRing(QQ, 'Q'); L = S.fraction_field(); Q = L.gen()
        source = lean_identity([L(0), 1/(Q-1), -1/(Q-1)])
        self.assertIn('def n0', source)
        self.assertIn('((0 : K) / 1)', source)
        self.assertIn('theorem algebra', lean_identity([L(0)]))

    def test_false_identity(self):
        S = PolynomialRing(QQ, 'Q'); L = S.fraction_field(); Q = L.gen()
        with self.assertRaisesRegex(ValueError, 'false'):
            lean_identity([1/(Q-1), 1/(Q-1)])
        with self.assertRaises(ValueError):
            lean_identity([L(0)], 'bad.namespace')

    def test_factored_content(self):
        S=PolynomialRing(QQ,names=['Q','V']);L=S.fraction_field();Q,V=L.gens()
        shared=(Q+V)**4
        terms=[shared/(Q-1),-shared/(Q-1)]
        source=lean_identity(terms,factor_content=True)
        self.assertIn('def shared',source)
        self.assertIn('have reduced_zero',source)
        self.assertIn('unfold c0 n0 m0 shared r0',source)
        self.assertIn('theorem algebra',lean_identity([L(0)],factor_content=True))

    @unittest.skipUnless(CHECK_LEAN, 'pass --lean for kernel checks')
    def test_kernel_acceptance_and_rejection(self):
        for count in (1, 3):
            S = PolynomialRing(QQ, names=['v'+str(i) for i in range(count)])
            L = S.fraction_field(); xs = list(map(L, S.gens()))
            x = xs[0]
            terms = [1/(x-1), -1/(x-1)] if count == 1 else [
                1/(x-xs[1]), 1/(xs[1]-xs[2]),
                -(x-xs[2])/((x-xs[1])*(xs[1]-xs[2]))]
            source = lean_identity(terms,factor_content=True)
            # Corrupt the claimed result while preserving the generated proof.
            wrong = source.replace(' = 0 := by\n', ' = 1 := by\n', 1)
            self.assertNotEqual(source, wrong)
            with tempfile.TemporaryDirectory() as tmp:
                for name, text, expected in [('good', source, True), ('bad', wrong, False)]:
                    path = Path(tmp)/(name+'.lean'); path.write_text(text)
                    proc = subprocess.run(['lake', 'env', 'lean', str(path)],
                        cwd=ROOT/'lean', capture_output=True, text=True, timeout=90)
                    accepted = proc.returncode == 0 and 'sorryAx' not in proc.stdout+proc.stderr
                    self.assertEqual(accepted, expected, proc.stdout+proc.stderr)


if __name__ == '__main__':
    unittest.main()
