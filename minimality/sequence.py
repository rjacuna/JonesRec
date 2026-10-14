"""Exact germ residual decisions from a certified input recurrence and anchored values."""
from sage.all import QQ, PolynomialRing
from .algebra import F, R, q, Q, trim, divide, encode_op
U=PolynomialRing(QQ,'q');qu=U.gen();K=U.fraction_field()


def at(a,n):
    a=F(a)
    den=K(a.denominator()(qu,qu**n))
    if not den:raise ValueError('coefficient pole at index '+str(n))
    return K(a.numerator()(qu,qu**n))/den


def regular_from(a,valid_from=0):
    """Exact conservative exponent-separation bound, followed by exact collision checks."""
    a=F(a)
    if not a:raise ValueError('zero regularity guard')
    last=valid_from-1
    for p in (a.numerator(),a.denominator()):
        terms=p.dict();es=[int(e) for e,j in terms]
        if len({j for e,j in terms})<2:continue
        bound=max(es)-min(es)+1
        for n in range(valid_from,bound):
            out={}
            for (e,j),c in terms.items():
                exponent=int(e)+int(j)*n;out[exponent]=out.get(exponent,0)+c
            if not any(out.values()):last=max(last,n)
    return int(last+1)



class Sequence:
    """Given Pf=0, propagate only at nonsingular indices; record all external anchors."""
    def __init__(self,P,values,valid_from=0):
        self.P=trim(P);self.values={int(n):K(v) for n,v in values.items()};self.anchors=dict(self.values)
        self.valid_from=valid_from
        if not self.P or not self.P[0]:raise ValueError('ordinary recurrence required')

    def value(self,n):
        if n in self.values:return self.values[n]
        r=len(self.P)-1
        if n<self.valid_from:raise ValueError('missing independent anchor before certified start')
        for j in range(self.valid_from,n+1):
            if j in self.values:continue
            b=j-r
            if b<self.valid_from or any(b+i not in self.values for i in range(r)):
                raise ValueError('missing independent anchor at index '+str(j))
            coeff=[at(a,b) for a in self.P]
            if not coeff[-1]:raise ValueError('leading singularity requires independent value '+str(j))
            self.values[j]=-sum(coeff[i]*self.values[b+i] for i in range(r))/coeff[-1]
        return self.values[n]

    def residual(self,B,n):
        return sum((at(b,n)*self.value(n+i) for i,b in enumerate(B)),K(0))

    def test(self,B):
        """A right factor's quotient is an independently checked residual recurrence."""
        T,rem=divide(self.P,B)
        if rem:raise ValueError('residual candidate does not right-divide input')
        d=len(T)-1
        start=max(self.valid_from,*[regular_from(a,self.valid_from) for a in T if a],
                  *[regular_from(b,self.valid_from) for b in B if b])
        # Both endpoint guards regular: zero window propagates forwards;
        # any nonzero within it cannot become an eventual zero tail.
        vals=[self.residual(B,n) for n in range(start,start+d)]
        return {'annihilates_germ':not any(vals),'window_start':start,'window_length':d,
                'residuals':[[start+i,str(v)] for i,v in enumerate(vals)],
                'quotient':encode_op(T),'factor':encode_op(B)}

    def nonzero(self):
        start=max(self.valid_from,regular_from(self.P[0],self.valid_from),
                  *[regular_from(a,self.valid_from) for a in self.P if a])
        for n in range(start,start+len(self.P)-1):
            if self.value(n):return {'index':n,'value':str(self.value(n))}
        raise ValueError('nonzero germ not established')
