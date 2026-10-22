"""Complete first-order class decisions and cyclic exterior lifting."""
from itertools import combinations
from sage.all import matrix, vector, PolynomialRing, QQ
from .algebra import (F,R,q,Q,sigma,trim,monic,product,divide,encode,decode,encode_op,
                      lclm,left_cofactor,casoratian_vectors,solution_rows,verify_product)
from .sequence import at, regular_from, K


def independent_basis(basis):
    """Linear independence over QQ(q), NOT over QQ(q,Q)."""
    U=PolynomialRing(QQ,'q');C=U.fraction_field();S=PolynomialRing(C,'Q');x=S.gen()
    def convert(a):
        a=F(a)
        def sub(p):return S({int(j):sum(C(c)*C(U.gen())**int(e) for (e,jj),c in p.dict().items() if jj==j)
                             for j in {j for e,j in p.dict()}})
        return S.fraction_field()(sub(a.numerator()))/sub(a.denominator())
    vals=list(map(convert,basis));D=S.one()
    for a in vals:D=D.lcm(a.denominator())
    rows=[S(a*D).list() for a in vals];n=max(map(len,rows));M=matrix(C,[a+[C(0)]*(n-len(a)) for a in rows])
    return [basis[int(i)] for i in M.pivot_rows()]


def direct_class(P,cls,seq):
    base=decode(cls['base_ratio']);basis=independent_basis([decode(a) for a in cls['basis']])
    L=None
    for b in basis:
        G=[-base*sigma(b)/b,F(1)]
        if divide(P,G)[1]:raise ValueError('invalid direct class')
        L=G if L is None else lclm(L,G)
    window=seq.test(L)
    result={'kind':'direct','class':cls,'class_annihilator':encode_op(L),'window':window}
    if not window['annihilates_germ']:
        result['excluded']=True;return result,None
    # Entire solution space of L is h times the rational basis; identify f by
    # a nonsingular finite initial-value system. The original Pf=0 is known.
    n=max(window['window_start'],regular_from(base),*[regular_from(b) for b in basis])
    d=len(basis);hv=K(1);rows=[];rhs=[]
    for t in range(d):
        rows.append([hv*at(b,n+t) for b in basis]);rhs.append(seq.value(n+t));hv*=at(base,n+t)
    M=matrix(K,rows)
    if not M.is_invertible():raise ValueError('dependent class basis at regular initial index')
    c=M.solve_right(vector(K,rhs))
    def lift(x):
        return F(x.numerator()(q))/F(x.denominator()(q))
    b=sum((lift(c[i])*basis[i] for i in range(d)),F(0))
    if not b:raise ValueError('nonzero sequence represented by zero class')
    G=[-base*sigma(b)/b,F(1)]
    test=seq.test(G)
    if not test['annihilates_germ']:raise ValueError('class reduction did not replay')
    result.update(excluded=False,reduction=encode_op(G),reduction_window=test)
    return result,G


def adjoint_class(P,cls,seq):
    """All left-factor families are tested by their common residual ratio.

    If a_i=base*sigma(R_i)/R_i, P=X_i B_i, X_i=1-a_i E,
    then z_i=R_i B_i f satisfies E z_i=(1/base)z_i. For any constants c_i,
    R=sum c_i R_i gives B=(sum c_i R_i B_i)/R. Thus a single regular
    residual row decides the entire family, including dimension>1.
    """
    base=decode(cls['base_ratio']);basis=independent_basis([decode(a) for a in cls['basis']])
    Bs=[]
    for b in basis:
        _,B=left_cofactor(P,base*sigma(b)/b);Bs.append(B)
    n=max(seq.valid_from,regular_from(base),*[regular_from(b) for b in basis],
          *[regular_from(a) for B in Bs for a in B if a])
    row=[at(b,n)*seq.residual(B,n) for b,B in zip(basis,Bs)]
    kernel=matrix(K,[row]).right_kernel()
    result={'kind':'adjoint','class':cls,'residual_index':n,'residual_row':list(map(str,row)),
            'residual_factors':[encode_op(B) for B in Bs],
            'excluded':kernel.dimension()==0}
    if kernel.dimension()==0:return result,None
    c=kernel.basis()[0]
    def lift(x):return F(x.numerator()(q))/F(x.denominator()(q))
    c=list(map(lift,c));den=sum((a*b for a,b in zip(c,basis)),F(0))
    if not den:raise ValueError('constant-independent basis produced zero family member')
    B=[sum((c[i]*basis[i]*Bs[i][j] for i in range(len(c))),F(0))/den for j in range(len(Bs[0]))]
    X=[F(1),-base*sigma(den)/den]
    if not verify_product(P,X,B):raise ValueError('left family identity failed')
    test=seq.test(B)
    if not test['annihilates_germ']:raise ValueError('left family zero residual did not propagate')
    result.update(reduction=encode_op(B),reduction_window=test)
    return result,B


def cyclic_lift(P,k,a):
    """Complete normalized lift when the universal Casoratian observation is cyclic.

    Noncyclic observations require a rational difference-system solver and
    remain OPEN; no failed finite ansatz is used as a nonexistence certificate.
    """
    r=len(P)-1;subsets=list(combinations(range(r),k));d=len(subsets)
    O=matrix(F,casoratian_vectors(P,k,d))
    if not O.is_invertible():return {'status':'open','reason':'noncyclic exterior observation requires complete rational-system lifting'},None
    y=[F(1)]
    for i in range(d-1):y.append(y[-1]*sigma(a,i))
    v=O.solve_right(vector(F,y))
    A=matrix(F,r,r,lambda i,j: int(j==i+1) if i<r-1 else -P[j]/P[-1])
    C=matrix(F,[[A.matrix_from_rows_and_columns(I,J).det() for J in subsets] for I in subsets])
    if C*v!=a*vector(F,[sigma(c) for c in v]):
        return {'status':'excluded','reason':'unique rational lift violates exterior invariance'},None
    if v[0]!=1:raise AssertionError('Casoratian normalization')
    # The first Plucker chart is nonzero. Reconstruct its k by r matrix [I|H].
    Z=matrix(F,k,r)
    for i in range(k):Z[i,i]=1
    lookup={I:i for i,I in enumerate(subsets)}
    for i in range(k):
        for j in range(k,r):
            I=tuple(t for t in range(k) if t!=i)+(j,)
            Z[i,j]=(-1)**(k-1-i)*v[lookup[I]]
    minors=vector(F,[Z.matrix_from_columns(I).det() for I in subsets])
    if minors!=v:return {'status':'excluded','reason':'unique rational lift is not decomposable'},None
    B=[-Z[i,k] for i in range(k)]+[F(1)]
    if divide(P,B)[1]:raise ValueError('decomposable lift failed exact right division')
    return {'status':'factor','factor':encode_op(B)},B


def rational_coboundary(c):
    """Complete rational sigma(r)/r=c decision in QQ(q)(Q).

    Factor into monic Q-polynomials; their q-orbit valuations telescope.
    Remaining constant must be an integral power of q (from Q^n).
    """
    U=PolynomialRing(QQ,'q');C=U.fraction_field();S=PolynomialRing(C,'Q');x=S.gen();Kx=S.fraction_field()
    def sub(p):
        out=S(0)
        for (e,j),v in p.dict().items():out+=C(v)*C(U.gen())**int(e)*x**int(j)
        return out
    def lift(p):
        out=F(0)
        for j,a in enumerate(S(p).list()):out+=F(a.numerator()(q))/F(a.denominator()(q))*Q**j
        return out
    def qpower(a):
        a=C(a);n=a.numerator();d=a.denominator()
        if len(n.dict())!=1 or len(d.dict())!=1:return None
        e,cn=next(iter(n.dict().items()));f,cd=next(iter(d.dict().items()))
        return int(e-f) if cn==cd else None
    def shift(f,n):
        f=S(f(x*C(U.gen())**n));return f/f.leading_coefficient()
    def orbit_index(f,g):
        d=f.degree()
        for i in range(d):
            if f[i]:
                if not g[i]:return None
                power=qpower(g[i]/f[i])
                if power is None or power%(i-d):return None
                n=power//(i-d)
                return n if shift(f,n)==g else None
        return None
    value=Kx(sub(F(c).numerator()))/Kx(sub(F(c).denominator()))
    if not value:return None
    groups=[];qvaluation=0
    for poly,sign in ((value.numerator(),1),(value.denominator(),-1)):
        for f,e in poly.factor():
            e=int(e)*sign;f=f/f.leading_coefficient()
            if f==x:qvaluation+=e;continue
            for rep,orders in groups:
                n=orbit_index(rep,f)
                if n is not None:orders[n]=orders.get(n,0)+e;break
            else:groups.append((f,{0:e}))
    if qvaluation:return None
    out=F(1)
    for rep,orders in groups:
        if sum(orders.values()):return None
        total=0
        for n in range(min(orders),max(orders)):
            total-=orders.get(n,0)
            if total:out*=lift(shift(rep,n))**total
    leftover=F(c)/(sigma(out)/out)
    if any(j for e,j in leftover.numerator().dict()) or any(j for e,j in leftover.denominator().dict()):return None
    exponent=qpower(C(sub(leftover.numerator())[0])/C(sub(leftover.denominator())[0]))
    if exponent is None:return None
    out*=F(Q)**exponent
    if sigma(out)/out!=F(c):raise AssertionError('rational coboundary reconstruction')
    return out


def merge_classes(classes):
    """Join ALL bases with equivalent hypergeometric type; do not lose mixtures."""
    merged=[]
    for cls in classes:
        a=decode(cls['base_ratio']);basis=[decode(b) for b in cls['basis']]
        for existing in merged:
            r=rational_coboundary(a/decode(existing['base_ratio']))
            if r is not None:
                existing['basis'] += [encode(r*b) for b in basis];break
        else:merged.append({'base_ratio':encode(a),'basis':[encode(b) for b in basis]})
    for cls in merged:cls['basis']=[encode(b) for b in independent_basis([decode(x) for x in cls['basis']])]
    return merged
