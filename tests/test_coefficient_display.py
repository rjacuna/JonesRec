"""Native Sage polynomial presentation and separate Ore action."""
import json
from pathlib import Path
import tempfile
import unittest
from sage.all import PolynomialRing, LaurentPolynomialRing, QQ, Integer, latex
from jonesrec import Knot, Operator, q, Q, E


class CoefficientDisplayTests(unittest.TestCase):
    def test_native_coefficient_tower_and_rendering(self):
        L=Operator([(q+q**-1)*Q**2,1-q**-2])
        base=LaurentPolynomialRing(QQ,'q')
        self.assertEqual(L.polynomial().parent(),PolynomialRing(PolynomialRing(base,'Q'),'E'))
        self.assertEqual(L[0].parent(),PolynomialRing(base,'Q'))
        self.assertEqual(L[0][2].parent(),base)
        self.assertEqual(L[0][2],base.gen()+base.gen()**-1)
        self.assertEqual(repr(L),repr(L.polynomial()))
        self.assertEqual(L._latex_(),latex(L.polynomial()))
        self.assertNotIn('hat',L._latex_())
        self.assertEqual(L.pretty(),str(L.polynomial()))
        self.assertEqual(Operator(L.polynomial()).op(),L.op())

    def test_ore_composition_and_action(self):
        shift,weight=Operator(E),Operator(Q)
        self.assertEqual((shift*weight).op(),(q*weight*shift).op())
        f=Knot.from_data('exponential',jones=lambda n:q**(n-1)).J()
        self.assertEqual(Operator(E-q)(f,3),0)
        self.assertEqual((shift*weight)(f,3),q**7)
        self.assertEqual((weight*shift)(f,3),q**6)

    def test_nested_indexing_preserves_public_coefficients(self):
        L=Operator([(q**2+1)/q*Q**-2+(q-1)/(q+1)*Q**3,0,1])
        view=L.coefficient(0)
        self.assertEqual(view.degrees(),(-2,3))
        self.assertEqual(L[0][-2],(q**2+1)/q)
        self.assertEqual(L[0][3],(q-1)/(q+1))
        self.assertEqual(L[0][0],0)
        self.assertEqual(L[1][0],0)
        from jonesrec._algebra import read_coefficient
        self.assertEqual(sum(L[0][j]*Q**j for j in view.degrees()),read_coefficient(L.coefficients()[0]))
        with self.assertRaises(IndexError): L[3]
        with self.assertRaises(ValueError): L[-1]

    def test_explicit_summaries_and_limits(self):
        huge=sum(q**i for i in range(400))
        L=Operator([huge*(Q+1),1])
        for text in (L.summary(),L.summary(style='latex'),L.pretty(max_terms=160)):
            self.assertIn('operator[i]',text)
        self.assertEqual(repr(L),repr(L.polynomial()))
        c=L.coefficient(0)
        self.assertIn('operator[0][j]',c.summary())
        self.assertIn('serialize',c[0].summary())
        self.assertEqual(repr(c[0]),str(c[0].op()))

    def test_rational_Q_and_q_coefficients_remain_exact(self):
        L=Operator([(Q+q)/(Q-q)])
        self.assertEqual(Operator(L.polynomial()).op(),L.op())
        c=L.coefficient(0)
        with self.assertRaises(ValueError): c[0]
        self.assertEqual(c.numerator()[1],1)
        self.assertEqual(c.denominator()[0],-q)
        R=Operator([Q/(q+1)])
        self.assertEqual(Operator(R.polynomial()).op(),R.op())
        self.assertEqual(R[0][1],1/(q+1))

    def test_optional_sparse_serialization(self):
        L=Operator([(q**2/3+Q**3)/(q*Q**2)])
        for coefficient in (L.coefficient(0),L.coefficient(0)[-2]):
            encoded=coefficient.serialize()
            data=json.loads(encoded)
            ring=PolynomialRing(QQ,names=data['variables'])
            def polynomial(rows):
                return sum(QQ(n)/QQ(d)*ring.monomial(*powers) for powers,n,d in rows)
            decoded=ring.fraction_field()(polynomial(data['numerator']))/polynomial(data['denominator'])
            self.assertEqual(decoded,coefficient.op())
            with tempfile.TemporaryDirectory() as directory:
                path=coefficient.serialize(Path(directory)/'coefficient.json')
                self.assertEqual(path.read_text(),encoded)
        native=L[0][-2]
        with tempfile.TemporaryDirectory() as directory:
            from sage.all import load
            path=Path(directory)/'coefficient.sobj'
            native.save(str(path))
            self.assertEqual(load(str(path)),native)

    def test_large_integer_is_not_truncated(self):
        c=Operator([Integer(2)**40000])[0][0]
        self.assertEqual(c,Integer(2)**40000)
        self.assertNotIn('serialize',str(c))

    def test_stored_seven_four_display(self):
        L=Knot('7_4').operator()
        self.assertEqual(repr(L),repr(L.polynomial()))
        self.assertEqual(L._latex_(),latex(L.polynomial()))
        self.assertEqual(Operator(L.polynomial()).op(),L.op())
        base=LaurentPolynomialRing(QQ,'q')
        for index in range(L.order()+1):
            self.assertEqual(L[index].base_ring(),base)
        values=[L[1][j] for j in range(26)]
        self.assertTrue(all(a.parent()==base for a in values))
        self.assertEqual(L.coefficient(3)[0].op(),L[3][0])


if __name__=='__main__':unittest.main()
