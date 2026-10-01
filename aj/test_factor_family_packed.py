"""Symbolic provenance and kernel rejection for supplied-family certificates."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from factor_family_packed import generate, prepare

ROOT = Path(__file__).resolve().parents[1]
BASIS = [{(0,0,0):1},{(1,0,0):1}]
VALUES = {0:{0:2},1:{0:1,1:1},2:{0:1,2:1}}


class Preparation(unittest.TestCase):
    def test_actual_polynomial_minor(self):
        r = prepare(BASIS,[0,1],VALUES,101,2)
        self.assertEqual(r['residues'], [[2,3],[3,5]])
        self.assertEqual(r['inverse'], [[5,98],[98,2]])
        self.assertEqual(r['needed'], [0,1,2])

    def test_dependent_family_stays_open(self):
        with self.assertRaisesRegex(ValueError,'singular'):
            prepare([BASIS[0],BASIS[0]],[0,1],VALUES,101,2)

    def test_missing_duplicate_and_nonprime_rejected(self):
        for rows, vals, p, g in [([0,0],VALUES,101,2),([0,1],{0:{0:2}},101,2),
                                ([0,1],VALUES,100,2),([0,1],VALUES,101,101)]:
            with self.assertRaises(ValueError): prepare(BASIS,rows,vals,p,g)

    def test_laurent_row_scaling(self):
        vals={0:{-1:2},1:{-1:1,0:1},2:{-1:1,1:1}}
        r=prepare([{(0,0,-2):1},{(1,1,0):1}],[0,1],vals,101,2)
        self.assertEqual(r['shifts'],[3,3])
        self.assertTrue(all(e>=0 for row in r['matrix'] for entry in row for e in entry))


@unittest.skipUnless(os.environ.get('JONESREC_LEAN_TESTS') == '1', 'set JONESREC_LEAN_TESTS=1 for kernel tests')
class Kernel(unittest.TestCase):
    def check_lean(self,text,valid=True):
        with tempfile.TemporaryDirectory(prefix='family-packed-') as d:
            path=Path(d)/'Certificate.lean';path.write_text(text)
            result=subprocess.run(['lake','env','lean',str(path)],cwd=ROOT/'lean',
                                  text=True,capture_output=True,timeout=180)
        if valid:
            self.assertEqual(result.returncode,0,result.stdout+result.stderr)
            self.assertNotIn('sorryAx',result.stdout)
            self.assertNotIn('Lean.ofReduceBool',result.stdout)
        else:
            self.assertNotEqual(result.returncode,0,'tampered certificate accepted')

    def test_two_dimensional_family(self):
        self.check_lean(generate(BASIS,[0,1],VALUES,101,2))

    def test_three_dimensional_vandermonde(self):
        vals={}
        for n in range(5):
            row={}
            for e in (0,n,2*n): row[e]=row.get(e,0)+1
            vals[n]=row
        self.check_lean(generate([{(j,0,0):1} for j in range(3)],[0,1,2],vals,101,2))

    def test_laurent_and_Q_dependent_basis(self):
        vals={0:{-1:2},1:{-1:1,0:1},2:{-1:1,1:1}}
        self.check_lean(generate([{(0,0,-2):1},{(1,1,0):1}],[0,1],vals,101,2))

    def test_value_matrix_inverse_tampering(self):
        text=generate(BASIS,[0,1],VALUES,101,2)
        changes=[('  | 0 => ((2) * q ^ (0 : ℤ))','  | 0 => ((3) * q ^ (0 : ℤ))'),
                 ('!![((2) * X ^ 0),','!![((3) * X ^ 0),'),
                 ('def BR : List (List ℕ) := [[5, 98], [98, 2]]',
                  'def BR : List (List ℕ) := [[6, 98], [98, 2]]')]
        for old,new in changes:
            self.assertIn(old,text)
            self.check_lean(text.replace(old,new,1),False)


if __name__ == '__main__': unittest.main()
