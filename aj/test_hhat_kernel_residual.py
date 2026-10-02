import unittest
from fractions import Fraction as F
from hhat_kernel_residual import kernel_ratio,residual_at

class KernelResidual(unittest.TestCase):
    def test_ratio_against_independent_quantum_factorial_kernel(self):
        A=F(2);q=A**-4;D=A**2-A**-2
        def integer(n): return (A**(2*n)-A**(-2*n))/D
        def factorial(n):
            r=F(1)
            for j in range(1,n+1):r*=integer(j)
            return r
        def weight(k,i):
            return (-1)**(k+i)*integer(i+1)*integer(2*i+2)/(D**(2*k)*factorial(k-i)*factorial(k+i+2))
        for k,i in [(0,0),(3,1),(5,5)]:
            self.assertEqual(kernel_ratio(q,q**k,q**i),weight(k+1,i)/weight(k,i))

    def test_cleared_residual_matches_direct_rational_weight(self):
        from sage.all import GF
        p=8388593;Fq=GF(p);q,Q,z=map(Fq,[2,3,7])
        op={(0,0,0):2,(1,1,-1):3,(2,0,2):-1}
        num,den=residual_at(op,2,3,p)
        c=[2,3*Q/q,-q**2]
        r0=Fq(1);r1=kernel_ratio(q,Q,z);r2=r1*kernel_ratio(q,q*Q,z)
        self.assertEqual(num(z)/den(z),c[0]*r0+c[1]*r1+c[2]*r2)
        self.assertLessEqual(num.degree(),4)

if __name__=='__main__': unittest.main()
