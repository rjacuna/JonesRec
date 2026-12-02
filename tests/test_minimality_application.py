"""Applied minimality retains its operands and displays the actual checked data."""
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from jonesrec import Knot, Operator, E, Q, q
from jonesrec._algebra import rings


class AppliedMinimalityTests(unittest.TestCase):
    def test_four_one_displays_replayable_numeric_witness(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(__file__).resolve().parents[1]
        K=Knot.from_receipt(root/'aj/data/stored_A_longitude_4_1_679c9022e7bb02f0.json',
                            database=Path(temporary.name)/'missing.sqlite',
                            workspace=temporary.name)
        application=K.operator()(K.J())
        result=application.certify_minimality(backend='ore-specialized',timeout=120)
        self.assertEqual(result.status,'conditional')
        self.assertTrue(result.details['certificate']['conditional_minimality_verified'])
        text=repr(result)
        self.assertIn('Minimality assuming annihilation:',text)
        self.assertIn('Remaining proper right-factor degrees: [1, 2]',text)
        self.assertIn('P_1 (E-degree 2)',text)
        self.assertIn('!= 0 at q = 2',text)
        self.assertIn('E-degree 1: excluded',text)
        self.assertIn('E-degree 2: excluded',text)
        self.assertIn('Adjoint search stopped after finding a sufficient cofactor.',text)
        self.assertNotIn('adjoint factor enumeration: partial',text)
        # Replay each displayed witness on independent sequence values, with
        # the factor transported from the zero-based recurrence to J's index.
        field,_,variable,_=rings()
        proof=result.details['certificate'];g=proof['specialization']['g']
        offset=result.details['index_start'];checked=0
        for job in proof['jobs']:
            for check in job['checks']:
                if 'factor' not in check:continue
                def polynomial(terms):
                    return sum((field(n)/d*(variable/field(g)**offset)**j
                                for j,n,d in terms),field(0))
                factor=Operator([polynomial(a[0])/polynomial(a[1]) for a in check['factor']])
                for j,value in enumerate(check['residuals']):
                    if value=='0':continue
                    n=check['window_start']+j+offset
                    residual=factor(K.J(),n)(g)
                    self.assertEqual(residual,field(value))
                    self.assertNotEqual(residual,0)
                    checked+=1
                    break
        self.assertGreater(checked,0)

    def test_application_retains_operator_and_function(self):
        f=lambda n:q**n
        L=Operator(E-q)
        applied=L(f)
        self.assertIs(applied.function,f)
        self.assertEqual(applied.operator.op(),L.op())
        self.assertEqual(applied(5),0)
        self.assertFalse(hasattr(L,'certify_minimality'))


if __name__=='__main__':unittest.main()
