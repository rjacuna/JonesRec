"""Exact Habiro adjoint decomposition by triangular pole elimination.

Works over Q(q,x), or F_p(x) with q specialized to a nonzero field element.
The latter is a diagnostic, never an identity over Q(q,x). No dense solve,
Jones operator, or geometric input enters the decomposition.
"""
from math import prod
from sage.all import PolynomialRing


class PoleUnboiler:
    def __init__(self, field, q, x, terms, order):
        self.K, self.q, self.x = field, field(q), field(x)
        self.terms = [list() for _ in range(order+1)]
        for i,j,e,c in terms:
            self.terms[i].append((int(j),int(e),int(c)))
        self.d = order
        self.a = min(j+i for i,row in enumerate(self.terms) for j,e,c in row)
        self.m = max(0,max(j-i for i,row in enumerate(self.terms) for j,e,c in row)-self.a)
        self.positive = order+self.m
        self.negative = order

    def H_at(self, i, exponent, sign):
        """h_i(q^exponent*x^sign), assembled in one polynomial coercion."""
        q,x,K=self.q,self.x,self.K
        ring=K.ring()
        if ring.ngens()==2:
            coefficients={}
            for j,e,c in self.terms[i]:
                mon=(e+exponent*j,sign*j)
                coefficients[mon]=coefficients.get(mon,0)+c
            loq=min(i for i,j in coefficients);lox=min(j for i,j in coefficients)
            return K(ring({(i-loq,j-lox):c for (i,j),c in coefficients.items()}))*q**loq*x**lox
        coefficients={}
        for j,e,c in self.terms[i]:
            coefficients[sign*j]=coefficients.get(sign*j,K.base_ring()(0))+c*q**(e+exponent*j)
        lo=min(coefficients)
        return K(ring({j-lo:c for j,c in coefficients.items()}))*x**lo

    def adjoint_residue(self, side, a):
        K,q,x=self.K,self.q,self.x
        p=q**a*(x if side==1 else 1/x)
        out=K(0)
        for i in range(self.d+1):
            plus=range(i+self.m);minus=range(i)
            if a not in (plus if side==1 else minus):continue
            den=prod((p-q**b*x for b in plus if not(side==1 and b==a)),start=K(1))
            den*=prod((p-q**b/x for b in minus if not(side==-1 and b==a)),start=K(1))
            out+=self.H_at(i,a-i,side)*(-1)**i*q**(i*(self.a+self.m)+i*(i-1)//2)*p**(i-self.a)/den
        return out

    def ratio(self, j, p, residue=None):
        K,q,x=self.K,self.q,self.x
        out=K(1)
        if j>0:
            for b in range(j):
                xx=q**b*x
                out*=(xx-1)*(p*xx-1/q)/(xx-1/q)
                if residue!=b:out/=xx-p
                else:out=-out
        elif j<0:
            for b in range(-j):
                xx=q**(-b)*x
                out*=(xx-q*p)*(xx-1)/(xx-q)
                if residue!=b:out/=xx*p-1
                else:out/=xx
        return out

    def at_one(self):
        K,q,x=self.K,self.q,self.x;out=K(0)
        for i in range(self.d+1):
            h=self.H_at(i,-i,0)
            r=q**(i*self.a)/prod((q**(-i)-q**b*x for b in range(self.m)),start=K(1))
            back=prod((x+1/x-q**(-b)-q**b for b in range(i)),start=K(1))
            out+=h*r/back
        return out

    def decompose(self, load=None, save=None, progress=None):
        coefficients={}
        for side,count in ((1,self.positive),(-1,self.negative)):
            for j in range(count,0,-1):
                index=side*j
                old=None if load is None else load(index)
                if old is not None:
                    coefficients[index]=self.K(old)
                    continue
                a=j-1;p=self.q**a*(self.x if side==1 else 1/self.x)
                target=self.adjoint_residue(side,a)
                for bigger in range(j+1,count+1):
                    target-=coefficients[side*bigger]*self.ratio(side*bigger,p,a)
                coefficients[index]=target/self.ratio(index,p,a)
                if save:save(index,str(coefficients[index]))
                if progress:progress(index,coefficients[index])
        old=None if load is None else load(0)
        if old is not None:coefficients[0]=self.K(old)
        else:
            coefficients[0]=self.at_one()-sum(c*self.ratio(j,self.K(1)) for j,c in coefficients.items())
            if save:save(0,str(coefficients[0]))
        # Every summand has only the enumerated simple poles, is regular at
        # zero (min(j+i)>=a), and bounded at infinity (m>=max(j-i)-a).
        # Residue matching plus evaluation at 1 proves the generic identity.
        return [coefficients[j] for j in range(-self.negative,self.positive+1)]

    def verify(self, coefficients):
        indexed=dict(zip(range(-self.negative,self.positive+1),coefficients))
        for side,count in ((1,self.positive),(-1,self.negative)):
            for a in range(count):
                p=self.q**a*(self.x if side==1 else 1/self.x)
                actual=sum(indexed[side*j]*self.ratio(side*j,p,a) for j in range(a+1,count+1))
                if actual!=self.adjoint_residue(side,a):raise ValueError('residue mismatch')
        if sum(c*self.ratio(j,self.K(1)) for j,c in indexed.items())!=self.at_one():
            raise ValueError('constant mismatch')
        return True
