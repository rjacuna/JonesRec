"""An operator maps callable Laurent-valued functions to callable functions."""
import unittest
from sage.all import LaurentPolynomialRing, QQ, Integer
from jonesrec import Operator, Knot, E, Q, q


class OperatorFunctionTests(unittest.TestCase):
    def setUp(self):
        self.ring=LaurentPolynomialRing(QQ,'q')
        self.t=self.ring.gen()

    def test_plain_function_is_lazy_and_laurent_valued(self):
        calls=[]
        def f(n):
            calls.append(n)
            return self.t**n
        L=Operator(E+Q)
        g=L(f)
        self.assertTrue(callable(g))
        self.assertEqual(calls,[])
        value=g(Integer(3))
        self.assertEqual(value,self.t**4+self.t**6)
        self.assertEqual(value.parent(),self.ring)
        self.assertEqual(g(3),value)
        self.assertEqual(calls,[3,4])
        self.assertEqual(L(f,3),value)

    def test_operator_composition_is_function_composition(self):
        f=lambda n:self.t**n+self.t**(-n)
        A,B=Operator(E+Q),Operator(E-Q)
        left=(A*B)(f)
        right=A(B(f))
        self.assertEqual(left.values(5),right.values(5))
        self.assertTrue(all(c.parent()==self.ring for c in left.values(5)))

    def test_zero_coefficients_do_not_evaluate_unused_terms(self):
        def f(n):
            if n==0: raise AssertionError('E f at zero only requires f(1).')
            return self.t**n
        self.assertEqual(Operator(E)(f)(0),self.t)
        self.assertEqual(Operator(0)(f)(0),0)

    def test_rational_output_and_poles(self):
        f=lambda n:self.ring.one()
        L=Operator([1/(Q-q)])
        with self.assertRaises(ZeroDivisionError): L(f)(1)
        value=L(f)(2)
        self.assertEqual(value,1/(self.t**2-self.t))
        self.assertEqual(value.parent(),self.ring.fraction_field())

    def test_jones_sequence_keeps_its_domain(self):
        K=Knot('3_1')
        result=K.operator()(K.J())
        self.assertTrue(callable(result))
        self.assertEqual(result.start,1)
        self.assertEqual(result(1),0)
        self.assertEqual(result(1).parent(),self.ring)
        with self.assertRaises(ValueError):result(0)


if __name__=='__main__':unittest.main()
