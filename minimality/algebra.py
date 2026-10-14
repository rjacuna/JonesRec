"""Exact rational Ore arithmetic. Run with Sage Python; never parse CAS strings.

E Q=q Q E. Wire polynomials use [q exponent,Q exponent,numerator,denominator].
"""
from itertools import combinations
from sage.all import QQ, ZZ, PolynomialRing, matrix, vector
from aj.ore_arithmetic import symbolic_q_shift, polynomial_zero_sum

R = PolynomialRing(QQ, names=('q', 'Q'))
q, Q = R.gens()
F = R.fraction_field()


def sigma(a, n=1):
    return symbolic_q_shift(F(a),n)


def trim(P):
    P = list(map(F, P))
    while P and not P[-1]:
        P.pop()
    return P


def product(A, B):
    A, B = trim(A), trim(B)
    if not A or not B:
        return []
    C = [F(0)]*(len(A)+len(B)-1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            C[i+j] += a*sigma(b, i)
    return trim(C)


def divide(P, B):
    """P=T B+remainder, exact RIGHT division."""
    P, B = trim(P), trim(B)
    if not B:
        raise ValueError('division by zero operator')
    T = [F(0)]*max(0, len(P)-len(B)+1)
    while P and len(P) >= len(B):
        d = len(P)-len(B)
        a = P[-1]/sigma(B[-1], d)
        T[d] += a
        for j, b in enumerate(B):
            P[d+j] -= a*sigma(b, d)
        P = trim(P)
    return trim(T), P



def verify_product(P,A,B,remainder=()):
    """Exact P=A B+remainder; no sequence fitting or modular acceptance."""
    P,A,B=trim(P),trim(A),trim(B);remainder=trim(remainder)
    count=max(len(P),len(A)+len(B)-1,len(remainder))
    for k in range(count):
        terms=[a*sigma(B[k-i],i) for i,a in enumerate(A)
               if 0<=k-i<len(B) and a and B[k-i]]
        if k<len(remainder):terms.append(remainder[k])
        if k<len(P):terms.append(-P[k])
        if not polynomial_zero_sum(terms):return False
    return True

def monic(P):
    P = trim(P)
    if not P:
        raise ValueError('zero operator')
    return [a/P[-1] for a in P]


def ordinary(P):
    """Strip E-adic valuation on the LEFT, preserving the annihilator germ."""
    P = trim(P)
    if not P:
        raise ValueError('zero operator')
    v = next(i for i, a in enumerate(P) if a)
    return monic([sigma(a, -v) for a in P[v:]]), v


def adjoint(P):
    """E^r P*, with anti(E)=E^-1; scalar/shift normalization is explicit."""
    P = trim(P)
    if not P or not P[0]:
        raise ValueError('ordinary nonzero operator required for adjoint')
    r = len(P)-1
    return [sigma(P[r-j], j) for j in range(r+1)]


def left_cofactor(P, adjoint_ratio):
    """Translate a right factor E-a of E^r P* into P=X B exactly.

    Adjointing E^r P*=H(E-a) gives P=(E^-1-a)H*E^r.
    Hence X=1-a E and B=E^-1 H*E^r. Verify the product independently.
    """
    P = trim(P)
    a = F(adjoint_ratio)
    if not a or divide(adjoint(P), [-a, 1])[1]:
        raise ValueError('ratio is not an adjoint right factor')
    X = [F(1), -a]
    # Solve P=X B from the top down, then independently check the product.
    B = [F(0)]*(len(P)-1)
    for i in range(len(B)-1, -1, -1):
        B[i] = sigma((P[i+1]-(B[i+1] if i+1<len(B) else 0))/X[1], -1)
    if not verify_product(P,X,B):
        raise ValueError('adjoint factor translation failed')
    return X, B



def dual_right_factor(P, Bdual):
    """Translate E^r P*=H Bdual into a verified original right factor.

    P=(Bdual* E^s)(E^-s H* E^r), where s=order(Bdual).
    Both Laurent products have nonnegative shifts; check P=T G exactly.
    """
    P=trim(P);Bdual=trim(Bdual);r=len(P)-1;s=len(Bdual)-1
    H,rem=divide(adjoint(P),Bdual)
    if rem or not 0<s<r:raise ValueError('proper adjoint right factor required')
    k=r-s
    T=[sigma(Bdual[s-j],j-s) for j in range(s+1)]
    G=[sigma(H[k-j],j-r) for j in range(k+1)]
    if not verify_product(P,T,G):raise ValueError('dual factor translation failed')
    return monic(G)

def polynomial_wire(p):
    return [[int(e), int(j), int(c.numerator()), int(c.denominator())]
            for (e, j), c in sorted(R(p).dict().items())]


def polynomial_read(rows):
    if not isinstance(rows, list):
        raise ValueError('polynomial term list required')
    out = R(0)
    for row in rows:
        if not isinstance(row, list) or len(row)!=4 or any(type(v) is not int for v in row):
            raise ValueError('four integer polynomial fields required')
        e, j, n, d = row
        if min(e, j)<0 or d<=0:
            raise ValueError('invalid polynomial exponent/denominator')
        out += QQ(n)/d*q**e*Q**j
    return out


def encode(a):
    a = F(a)
    return {'num': polynomial_wire(a.numerator()), 'den': polynomial_wire(a.denominator())}


def decode(data):
    if not isinstance(data, dict) or set(data)!={'num','den'}:
        raise ValueError('rational function wire object required')
    d = polynomial_read(data['den'])
    if not d:
        raise ValueError('zero rational denominator')
    return F(polynomial_read(data['num']))/F(d)


def encode_op(P):
    return [encode(a) for a in trim(P)]


def decode_op(P):
    return trim([decode(a) for a in P])


def from_stored(record):
    rows = record['coefficients']; r = record['order']
    if type(r) is not int or r<0 or not rows:
        raise ValueError('invalid operator record')
    out = [F(0)]*(r+1)
    for row in rows:
        if len(row)!=4 or any(type(v) is not int for v in row):
            raise ValueError('stored rows must be four integers')
        b, j, e, c = row
        if not 0<=b<=r:
            raise ValueError('shift outside declared order')
        out[b] += c*F(q)**e*F(Q)**j
    if not out[-1]:
        raise ValueError('declared order differs from coefficients')
    return out


def classical(P):
    """Gauss-normalize at q-1, factor over QQ(Q), and compute subset sums."""
    P = trim(P); r = len(P)-1
    def v(p):
        p=R(p); n=0
        while p(1,Q)==0:
            p=R(p/(q-1)); n+=1
        return n
    vals = [v(a.numerator())-v(a.denominator()) if a else None for a in P]
    lowest = min(a for a in vals if a is not None)
    U = PolynomialRing(QQ,'Q'); K = U.fraction_field(); S = PolynomialRing(K,'E')
    def at_one(a):
        if not a:
            return K(0)
        a = a/F(q-1)**lowest
        num = a.numerator()(1,U.gen()); den = a.denominator()(1,U.gen())
        if not den:
            raise ValueError('normalization left a pole at q=1')
        return K(num)/K(den)
    eps = S([at_one(a) for a in P]); fac = eps.factor()
    horizontal = vals[0]==lowest==vals[-1]
    degrees = [int(f.degree()) for f,m in fac for _ in range(m) if f.degree()>0]
    sums = {0}
    for d in degrees:
        sums |= {s+d for s in list(sums)}
    orders = sorted(s for s in sums if 0<s<r) if horizontal else list(range(1,r))
    linear=[]
    if horizontal:
        for f,m in fac:
            if f.degree()==1:
                a=-f[0]/f[1]
                linear.append(encode(F(R(a.numerator()(Q)))/F(R(a.denominator()(Q)))))
    return {'linear_ratios':linear,'order':r,'valuation':int(lowest),'horizontal':horizontal,
            'factors':[{'polynomial':str(f),'degree':int(f.degree()),'multiplicity':int(m)} for f,m in fac],
            'admissible_orders':orders,
            'irreducible':bool(horizontal and len(fac)==1 and fac[0][1]==1 and fac[0][0].degree()==r)}


def solution_rows(P, length):
    """Universal rows u_t: all initial values are independent coordinates."""
    P = ordinary(P)[0]; r = len(P)-1
    if r<1:
        raise ValueError('positive-order operator required')
    rows = [vector(F,[int(i==j) for j in range(r)]) for i in range(min(r,length))]
    for t in range(r,length):
        n = t-r
        rows.append(-sum((sigma(P[i],n)*rows[n+i] for i in range(r)),vector(F,r))/sigma(P[r],n))
    return rows


def casoratian_vectors(P, k, count):
    r = len(trim(P))-1
    if not 1<=k<=r or not trim(P)[0]:
        raise ValueError('ordinary operator and 1<=k<=order required')
    rows = solution_rows(P,count+k-1); subsets=list(combinations(range(r),k))
    return [vector(F,[matrix(F,[[rows[t+a][i] for i in I] for a in range(k)]).det()
                       for I in subsets]) for t in range(count)]


def verify_universal(P, k, W):
    W = trim(W)
    if not W:
        raise ValueError('zero Casoratian annihilator')
    V = casoratian_vectors(P,k,len(W))
    if any(not polynomial_zero_sum([w*v[j] for w,v in zip(W,V)]) for j in range(len(V[0]))):
        raise ValueError('universal Casoratian identity failed')
    return True


def lclm(A, B):
    """Small exact left multiple via a full rational-function nullspace."""
    A, B = trim(A), trim(B)
    for degree in range(max(len(A),len(B))-1,len(A)+len(B)-1):
        aa=[product([F(0)]*i+[F(1)],A) for i in range(degree-len(A)+2)]
        bb=[product([F(0)]*i+[F(1)],B) for i in range(degree-len(B)+2)]
        M=matrix(F,[v+[F(0)]*(degree+1-len(v)) for v in aa]+[
            [-c for c in v]+[F(0)]*(degree+1-len(v)) for v in bb]).transpose()
        for v in M.right_kernel().basis():
            C=trim([sum(v[i]*(aa[i][j] if j<len(aa[i]) else 0) for i in range(len(aa))) for j in range(degree+1)])
            if C:
                C=monic(C)
                if divide(C,A)[1] or divide(C,B)[1]:raise AssertionError('lclm identity')
                return C
    raise AssertionError('left common multiple not found')
