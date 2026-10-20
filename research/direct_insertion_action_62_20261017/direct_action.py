"""Direct annular insertion algebra from the cut's spin-half weight set.

No diagram-state enumeration is used. The knot-specific initial state is a
separate, certified projected-moment input; this does not compute it afresh.
"""
from sage.all import LaurentPolynomialRing,PolynomialRing,QQ,matrix

def derive(exterior_strands):
    if exterior_strands<0 or exterior_strands%2:
        raise ValueError('This constructor requires an even number of spin-half exterior strands')
    base=LaurentPolynomialRing(QQ,'A');A=base.gen()
    R=PolynomialRing(base,'y');y=R.gen();P=PolynomialRing(R,'z');z=P.gen()
    half=exterior_strands//2;chi=z-y
    for r in range(1,half+1):
        chi*=z*z-(A**(4*r)+A**(-4*r))*y*z+y*y+(A**(4*r)-A**(-4*r))**2
    d=chi.degree()
    # Prove the weight-root factorization exactly in a Laurent extension.
    ext=LaurentPolynomialRing(QQ,names=('a','s'));a,s=ext.gens()
    roots=[-(a**(4*r)*s+a**(-4*r)/s) for r in range(-half,half+1)]
    coeff=[sum(c(a)*(-(s+s**-1))**ey for ey,c in enumerate(R(v))) for v in chi.list()]
    assert all(sum(c*root**k for k,c in enumerate(coeff))==0 for root in roots)
    assert len(set(roots))==d
    companion=matrix(R,d,d,lambda i,j:1 if i<d-1 and j==i+1 else -chi[j] if i==d-1 else 0)
    assert companion.charpoly().list()==chi.list()
    return base,R,P,chi,companion
