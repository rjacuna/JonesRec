"""Reverse stored H_5_2 through the Habiro kernel, with independent checks.

Construct an adjoint certificate by a 6x6 solve over Q(q,x); x=q^N.
Construction reads neither stored A nor any skein matrix. An extra order-two
left factor remains. Independent empty-skein checks certify its removal.
"""
import hashlib
import json
import sqlite3
import time
from pathlib import Path
from sage.all import PolynomialRing,matrix,vector,lcm
from figure_eight_unboil import ROOT,K,q,x,shift,kernel


def read_operator(kind):
    with sqlite3.connect((ROOT/'out/jonesrec_ops.sqlite').as_uri()+'?mode=ro',uri=True) as db:
        row=db.execute('SELECT id,ord,coeffs FROM ops WHERE knot=? AND kind=? '
                       'ORDER BY valid DESC,ord ASC,terms ASC,id DESC LIMIT 1',('5_2',kind)).fetchone()
    if row is None:raise ValueError('missing stored operator')
    return {'revision':row[0],'order':row[1],'coefficients':json.loads(row[2])}


def monic(a):return [c/a[-1] for c in a]


def ore_product(a,b):
    out=[K(0)]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b):out[i+j]+=c*shift(d,i)
    return out


def ore_divide(a,b):
    """a=quotient*b+remainder; coefficients multiply on the left."""
    if not b or not b[-1]:raise ValueError('nonzero leading divisor required')
    remainder=list(a);quotient=[K(0)]*max(0,len(a)-len(b)+1)
    while remainder and not remainder[-1]:remainder.pop()
    while len(remainder)>=len(b):
        i=len(remainder)-len(b);c=remainder[-1]/shift(b[-1],i);quotient[i]+=c
        for j,d in enumerate(b):remainder[i+j]-=c*shift(d,i)
        while remainder and not remainder[-1]:remainder.pop()
    return quotient,remainder


def construct(candidate=None,seed=None):
    candidate=read_operator('C') if candidate is None else candidate
    # C(0)=J(1)=1. C(1) follows from independent ordinary Jones, with
    # J(2)=q-q^2+2*q^3-q^4+q^5-q^6 and B_1(q^2)=q^2+q^-2-q-q^-1.
    seed=[K(1),-q**2-q**4] if seed is None else list(map(K,seed))
    if len(seed)!=2:raise ValueError('two cyclotomic initial values required')
    P=PolynomialRing(K,'s');s=P.gen();F=P.fraction_field()
    H=[sum(F(co)*q**e*s**j for b,j,e,co in candidate['coefficients'] if b==i)
       for i in range(candidate['order']+1)]
    if len(H)!=3 or H[-1]!=1:raise ValueError('monic order-two H required')
    d=lambda ss:x+1/x-ss-1/ss
    r=1/(s**2*(s-x))
    plus=lambda xx:s*(xx-1)*(xx-1/(q*s))/((xx-s)*(xx-1/q))
    minus=lambda xx:(xx-q*s)*(xx-1)/((xx-q)*(xx*s-1))
    ratios={0:F(1)}
    for j in range(1,4):ratios[j]=ratios[j-1]*plus(q**(j-1)*x)
    for j in range(1,3):ratios[-j]=ratios[1-j]*minus(q**(1-j)*x)
    adjoint=H[0]*r+H[1](s=s/q)*r(s=s/q)/d(s)+r(s=s/q**2)/(d(s)*d(s/q))
    cols=[ratios[j] for j in range(-2,4)]
    den=lcm([f.denominator() for f in cols+[adjoint]])
    polynomials=[P(f*den) for f in cols+[adjoint]]
    height=1+max(f.degree() for f in polynomials)
    system=matrix(K,[[f[j] for f in polynomials[:-1]] for j in range(height)])
    target=vector(K,[polynomials[-1][j] for j in range(height)])
    coefficients=list(system.solve_right(target))
    if sum(c*f for c,f in zip(coefficients,cols))!=adjoint:
        raise ValueError('adjoint identity failed')
    forcing=K((H[1](s=1/q)*r(s=1/q)/d(F(1))+
               r(s=1/q**2)/(d(F(1))*d(F(1/q))))*seed[0]+
              r(s=1/q)/d(F(1))*seed[1])
    # Shift N -> N+2 to make the lowest Jones shift zero. The relation
    # now holds for base N>=1: its original center is N+2 and lowest color N.
    forward=[shift(c,2) for c in coefficients];f=shift(forcing,2)
    if not f:raise ValueError('zero forcing needs a different homogenization')
    operator=monic(ore_product([-shift(f,1)/f,K(1)],forward))
    return {'candidate':candidate,'seed':seed,'H':H,'certificate':r,
            'adjoint':adjoint,'ratios':cols,'inhomogeneous':coefficients,
            'forcing':forcing,'operator':operator,'system_dimensions':system.dimensions()}


def verify_lift(lift):
    coefficients=lift['inhomogeneous'];H=lift['H'];r=lift['certificate'];s=r.parent().gen()
    if sum(c*f for c,f in zip(coefficients,lift['ratios']))!=lift['adjoint']:
        raise ValueError('adjoint identity failed')
    # Product reindexing supplies the all-k identity; these additional
    # polynomial checks catch changes in ratios and indexing conventions.
    for k in range(2,5):
        lhs=sum(c*shift(kernel(k),j) for c,j in zip(coefficients,range(-2,4)))
        rhs=H[0](s=q**k)*r(s=q**k)*kernel(k)
        rhs+=H[1](s=q**(k-1))*r(s=q**(k-1))*kernel(k-1)
        rhs+=r(s=q**(k-2))*kernel(k-2)
        if lhs!=rhs:raise ValueError('kernel adjoint check failed')
    boundary=K(0)
    for k in (0,1):
        lhs=sum(c*shift(kernel(k),j) for c,j in zip(coefficients,range(-2,4)))
        rhs=H[0](s=q**k)*r(s=q**k)*kernel(k)
        if k:rhs+=H[1](s=1)*r(s=1)
        boundary+=(lhs-rhs)*lift['seed'][k]
    if boundary!=lift['forcing']:raise ValueError('lower endpoint forcing failed')
    # Independent geometric verification follows construction; it is never
    # used as a source of telescoper coefficients.
    from skein_store import Store,digest
    from trefoil_pipeline import DEFAULT_DB
    from twist52_pipeline import RUN
    from quantum_longitude import FM,M,tm,semilinear_apply
    store=Store(DEFAULT_DB)
    source=store.get(RUN,'matrix',0)
    if source is None:raise ValueError('independent 5_2 matrix missing')
    E=matrix(FM,source['reduced_E'])
    # The independent ordinary Jones calculation fixes the seed and mirror.
    from sage.all import QQ
    T=PolynomialRing(QQ,'t').fraction_field();tt=T.gen()
    handedness=store.get(RUN,'geometry','handedness')
    ordinary=T(handedness['stored_convention_J2'])
    def ordinary_transport(p):
        assert all(int(e)%4==0 for e in p.dict())
        return sum(K(co)*q**(-int(e)//4) for e,co in p.dict().items())
    J2=ordinary_transport(ordinary.numerator())/ordinary_transport(ordinary.denominator())
    if lift['seed'][0]!=1 or J2!=lift['seed'][0]+kernel(1)(q=q,x=q**2)*lift['seed'][1]:
        raise ValueError('independent ordinary Jones seed mismatch')
    def transport(f):
        def sub(p):return sum(FM(co)*tm**(-4*i)*M**(2*j) for (i,j),co in p.dict().items())
        return sub(f.numerator())/sub(f.denominator())
    def residual(operator):
        state=vector(FM,[1,0,0,0]);out=vector(FM,4)
        for i,f in enumerate(operator):
            out+=transport(f)*state
            if i+1<len(operator):state=semilinear_apply(E,state,-1)
        if out!=0:raise ValueError('operator does not kill the empty skein')
        return list(map(str,out))
    print('checking recovered order-six empty-skein expression',flush=True)
    recovered_residual=residual(lift['operator'])
    stored=read_operator('A')
    A=monic([sum(K(co)*q**(e-j)*x**j for b,j,e,co in stored['coefficients'] if b==i)
             for i in range(stored['order']+1)])
    quotient,remainder=ore_divide(lift['operator'],A)
    if remainder:raise ValueError('stored A is not a right divisor of recovered operator')
    if ore_product(quotient,A)!=lift['operator']:raise ValueError('Ore factor identity failed')
    print('checking stored order-four empty-skein expression',flush=True)
    stored_residual=residual(A)
    # All-index coefficient regularity, rather than numerical prefix probes.
    from newton_trace_intertwiner import orbit_nonzero
    from sage.all import QQ
    T=PolynomialRing(QQ,'q').fraction_field();qq=T.gen()
    PS=PolynomialRing(T,'s');ss=PS.gen();KS=PS.fraction_field()
    def orbit(f):
        def sub(p):return sum(T(co)*qq**i*(qq*ss)**j for (i,j),co in p.dict().items())
        return KS(sub(f.numerator()))/sub(f.denominator())
    regularity={name:[orbit_nonzero(orbit(f).denominator(),1) for f in op]
                for name,op in [('recovered',lift['operator']),('stored_A',A),('quotient',quotient)]}
    return {'matrix_sha256':digest(source),'recovered_empty_skein_residual':recovered_residual,
            'stored_A_empty_skein_residual':stored_residual,'stored_A_revision':stored['revision'],
            'stored_A_order':stored['order'],'independent_J2':str(J2),
            'initial_C_from_independent_J2':True,'left_quotient_coefficients':list(map(str,quotient)),
            'left_quotient_order':len(quotient)-1,'exact_Ore_factorization':True,
            'orbit_regularity':regularity}


def solve():
    started=time.time();lift=construct();checks=verify_lift(lift)
    from skein_store import Store,digest
    from trefoil_pipeline import DEFAULT_DB
    from figure_eight_pipeline import immutable_export
    record={'schema':'twist52-unboil-H-v1',
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'input_C_candidate':lift['candidate'],'initial_C':list(map(str,lift['seed'])),
            'initial_source':'C0=1; C1 from independently fixed ordinary Jones and triangular Habiro inversion',
            'variables':'q indeterminate; x=q^N; s=q^k; E x=q x E',
            'certificate_r':str(lift['certificate']),
            'linear_system_dimensions':list(map(int,lift['system_dimensions'])),
            'inhomogeneous_shifts':list(range(-2,4)),
            'inhomogeneous_coefficients':list(map(str,lift['inhomogeneous'])),
            'inhomogeneous_forcing':str(lift['forcing']),
            'recovered_order':len(lift['operator'])-1,
            'recovered_monic_coefficients':list(map(str,lift['operator'])),
            'checks':checks,'construction_reads_skein_data':False,
            'construction_reads_stored_A':False,'verification_uses_existing_matrix':True,
            'new_longitude_matrix_computed':False,'recovered_equals_stored_A':False,
            'stored_A_annihilation_certified_by_empty_skein':True,
            'proof':'Write B_k(x)=prod_(j=1)^k(x+x^-1-q^j-q^-j), d(s)=x+x^-1-s-s^-1, and r(s)=1/(s^2(s-x)). Product reindexing gives B_k(q^j x)/B_k(x) for shifts j=-2,...,3. The exact 6x6 solve proves sum_j a_j B_k(q^j x)=H0(q^k)r(q^k)B_k(x)+H1(q^(k-1))r(q^(k-1))B_(k-1)(x)+r(q^(k-2))B_(k-2)(x) for every k>=2. The separately checked k=0,1 defects yield forcing f(x). For any sequence c satisfying Hc=0 with the two specified seeds, sum through T=N+3, first at generic x. Reindexing leaves only r(q^T)B_T(H0(q^T)c_T+H1(q^T)c_(T+1))+r(q^(T-1))B_(T-1)c_(T+1), plus f(x). At x=q^N, N>=3, the upper terms vanish and all their denominators are nonzero. Internal removable poles are cancelled before specialization. B_(N+j)(q^(N+j))=0 identifies the six sums with Jstar(N+j). Shift by two and homogenize to obtain the monic order-six operator for every base color N>=1. Independent exact skein reductions certify both this operator and the stored order-four right divisor annihilate actual J. Factorization alone is not used to infer annihilation of the divisor.',
            'minimality_claimed':False,'lean_certified':False}
    task=digest({'schema':record['schema'],'source':record['source_sha256'],
                 'input':record['input_C_candidate'],'matrix':checks['matrix_sha256']})
    Store(DEFAULT_DB).put(task,'result',0,record)
    target=immutable_export('twist52_unboil',record)
    print('PASS H-only reverse lift; order-six = order-two * stored order-four; both empty-skein residuals zero',flush=True)
    print('SAVED',target,'seconds',round(time.time()-started,2),flush=True)
    return record


if __name__=='__main__':solve()
