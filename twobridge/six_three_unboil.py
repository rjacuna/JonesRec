"""Reverse H_6_3 without restarting the incomplete skein computation.

Prove P12=R5*Astored and Astored*Jstar=0, where Jstar is the transform of
H's uniquely seeded solution. Actual Jones agrees through its seven initial
values. This proves equivalence of the two stored annihilation assertions;
it does NOT prove either assertion for the actual knot at all indices.
"""
import hashlib
import json
import sqlite3
import time
from pathlib import Path
from sage.all import QQ,PolynomialRing,matrix,vector,lcm,Knot,BraidGroup
from figure_eight_unboil import ROOT,K,q,x,shift,kernel
from twist52_unboil import monic,ore_product,ore_divide

BRAID=[1,-2,1,-2,-2,1]


def read_operator(kind):
    with sqlite3.connect((ROOT/'out/jonesrec_ops.sqlite').as_uri()+'?mode=ro',uri=True) as db:
        row=db.execute('SELECT id,ord,coeffs FROM ops WHERE knot=? AND kind=? '
                       'ORDER BY valid DESC,ord ASC,terms ASC,id DESC LIMIT 1',('6_3',kind)).fetchone()
    if row is None:raise ValueError('missing stored 6_3 operator')
    return {'revision':row[0],'order':row[1],'coefficients':json.loads(row[2])}


def independent_J(N):
    p=Knot(BraidGroup(3)(BRAID)).colored_jones_polynomial(N)
    return sum(K(c)*q**int(e) for e,c in p.dict().items())


def initial_data():
    initial=[];seeds=[]
    for N in range(1,5):
        j=independent_J(N);initial.append(j)
        c=(j-sum(kernel(k)(q=q,x=q**N)*seeds[k] for k in range(N-1)))
        c/=kernel(N-1)(q=q,x=q**N)
        seeds.append(c)
    return initial,seeds


def adjoint(H,r):
    s=r.parent().gen();back=r.parent()(1);out=r.parent()(0)
    for j,h in enumerate(H):
        if j:back*=x+1/x-s/q**(j-1)-q**(j-1)/s
        out+=h(s=s/q**j)*r(s=s/q**j)/back
    return out


def forcing_at_zero(H,r,seeds):
    """The k<order zero-extension defects; no upper endpoint is dropped."""
    s=r.parent().gen();out=K(0)
    for k,c in enumerate(seeds):
        back=K(1)
        for j,h in enumerate(H):
            if j:back*=x+1/x-q**(k-j+1)-q**(-k+j-1)
            if j>k:out+=h(s=q**(k-j))*r(s=q**(k-j))*kernel(k)*c/back
    return out


def construct(candidate=None):
    """Only stored H and four independent Jones seeds enter construction."""
    candidate=read_operator('C') if candidate is None else candidate
    if candidate['order']!=4:raise ValueError('order-four H required')
    P=PolynomialRing(K,'s');s=P.gen();F=P.fraction_field()
    H=[sum(F(c)*q**e*s**j for b,j,e,c in candidate['coefficients'] if b==i)
       for i in range(5)]
    # Three finite poles provide the required decay at infinity. A cancellation
    # at s=0 is checked by the exact identity, not presumed from H's order.
    r=1/(s**3*(s-x)*(s-q*x)*(s-q**2*x))
    plus=lambda xx:s*(xx-1)*(xx-1/(q*s))/((xx-s)*(xx-1/q))
    minus=lambda xx:(xx-q*s)*(xx-1)/((xx-q)*(xx*s-1))
    ratios={0:F(1)}
    for j in range(1,8):ratios[j]=ratios[j-1]*plus(q**(j-1)*x)
    for j in range(1,5):ratios[-j]=ratios[1-j]*minus(q**(1-j)*x)
    cols=[ratios[j] for j in range(-4,8)];target=adjoint(H,r)
    den=lcm([f.denominator() for f in cols+[target]])
    polynomials=[P(f*den) for f in cols+[target]]
    height=1+max(p.degree() for p in polynomials)
    system=matrix(K,[[p[j] for p in polynomials[:-1]] for j in range(height)])
    rhs=vector(K,[polynomials[-1][j] for j in range(height)])
    coefficients=list(system.solve_right(rhs))
    if sum(c*f for c,f in zip(coefficients,cols))!=target:
        raise ValueError('generic adjoint identity failed')
    initial,seeds=initial_data();forcing=forcing_at_zero(H,r,seeds)
    forward=[shift(c,4) for c in coefficients];f=shift(forcing,4)
    if not f:raise ValueError('zero forcing requires a different homogenization')
    operator=monic(ore_product([-shift(f,1)/f,K(1)],forward))
    return {'candidate':candidate,'H':H,'r':r,'ratios':cols,
            'coefficients':coefficients,'forcing':forcing,'operator':operator,
            'initial_J':initial,'initial_C':seeds,'system_dimensions':system.dimensions()}


def orbit_certificate(f):
    """Check the denominator at x=q^N for every N>=1, by finite support."""
    from newton_trace_intertwiner import orbit_nonzero
    T=PolynomialRing(QQ,'q').fraction_field();qq=T.gen()
    PS=PolynomialRing(T,'s');s=PS.gen();F=PS.fraction_field()
    def sub(p):return sum(T(c)*qq**i*(qq*s)**j for (i,j),c in p.dict().items())
    g=F(sub(f.numerator()))/sub(f.denominator())
    return orbit_nonzero(g.denominator(),1)


def verify_lift(lift):
    H=lift['H'];r=lift['r'];s=r.parent().gen();coeff=lift['coefficients']
    if sum(c*f for c,f in zip(coeff,lift['ratios']))!=adjoint(H,r):
        raise ValueError('generic adjoint identity failed')
    # Independently evaluate two kernel polynomials, in addition to the
    # all-index rational identity justified by product reindexing.
    for k in (4,5):
        lhs=sum(c*shift(kernel(k),j) for c,j in zip(coeff,range(-4,8)))
        rhs=sum(H[j](s=q**(k-j))*r(s=q**(k-j))*kernel(k-j) for j in range(5))
        if lhs!=rhs:raise ValueError('kernel polynomial identity failed')
    boundary=K(0)
    for k in range(4):
        lhs=sum(c*shift(kernel(k),j) for c,j in zip(coeff,range(-4,8)))
        rhs=sum(H[j](s=q**(k-j))*r(s=q**(k-j))*kernel(k-j) for j in range(k+1))
        boundary+=(lhs-rhs)*lift['initial_C'][k]
    if boundary!=lift['forcing']:raise ValueError('zero-extension endpoint failed')
    forward=[shift(c,4) for c in coeff];f=shift(boundary,4)
    if monic(ore_product([-shift(f,1)/f,K(1)],forward))!=lift['operator']:
        raise ValueError('homogenized operator mismatch')
    # Stored A is read only here, AFTER construction and kernel checking.
    stored=read_operator('A')
    A=monic([sum(K(c)*q**(e-j)*x**j for b,j,e,c in stored['coefficients'] if b==i)
             for i in range(stored['order']+1)])
    quotient,remainder=ore_divide(lift['operator'],A)
    if remainder:raise ValueError('stored A is not a right divisor')
    if ore_product(quotient,A)!=lift['operator']:raise ValueError('Ore factor identity failed')
    print('PASS exact P12=R5*Astored; checking all-index regularity',flush=True)
    regularity={name:[orbit_certificate(c) for c in op]
                for name,op in [('P',lift['operator']),('R',quotient),('A',A),('inhomogeneous',forward)]}
    T=PolynomialRing(QQ,'q').fraction_field();qq=T.gen()
    PS=PolynomialRing(T,'s');ss=PS.gen();F=PS.fraction_field()
    HH=[sum(F(c)*qq**e*ss**j for b,j,e,c in lift['candidate']['coefficients'] if b==i)
        for i in range(5)]
    from newton_trace_intertwiner import orbit_nonzero
    regularity['H_leading_numerator']=orbit_nonzero(HH[-1].numerator(),1)
    regularity['H_leading_denominator']=orbit_nonzero(HH[-1].denominator(),1)
    C=list(map(lambda c:T(str(c)),lift['initial_C']))
    needed=stored['order']+len(quotient)-1
    while len(C)<needed:
        k=len(C)-4
        C.append(-sum(HH[j](s=qq**k)*C[k+j] for j in range(4))/HH[4](s=qq**k))
    Jstar=[]
    for N in range(1,needed+1):
        bk=T(1);value=C[0]
        for k in range(1,N):
            bk*=qq**N+qq**(-N)-qq**k-qq**(-k);value+=bk*C[k]
        Jstar.append(value)
    residual_initial=[]
    for N in range(1,len(quotient)):
        value=sum(T(str(c(q=q,x=q**N)))*Jstar[N+i-1] for i,c in enumerate(A))
        if value:raise ValueError('A residual initial value is nonzero')
        residual_initial.append(str(value))
    # P Jstar=0 and P=R A give a KNOWN recurrence for A Jstar. Regular
    # monic R and these five zero initials prove A Jstar=0 at ALL indices.
    independent=[]
    for N in range(1,stored['order']+1):
        actual=independent_J(N)
        if T(str(actual))!=Jstar[N-1]:raise ValueError('actual Jones initial mismatch')
        independent.append(str(actual))
    print('PASS five residual seeds; seven independent Jones initials; no geometric claim',flush=True)
    return {'stored_A_revision':stored['revision'],'stored_A_order':stored['order'],
            'monic_A_coefficients':list(map(str,A)),
            'left_quotient_coefficients':list(map(str,quotient)),
            'left_quotient_order':len(quotient)-1,'exact_Ore_factorization':True,
            'orbit_regularity':regularity,'A_Jstar_residual_initial':residual_initial,
            'independent_J_initial':independent,
            'A_annihilates_seeded_transform_all_indices':True,
            'actual_J_annihilation_proved':False,'actual_C_annihilation_proved':False,
            'skein_matrix_read':False,'skein_matrix_recomputed':False,
            'actual_annihilation_assertions_equivalent':True}


def solve():
    started=time.time();lift=construct();checks=verify_lift(lift)
    from skein_store import Store,digest
    from trefoil_pipeline import DEFAULT_DB
    from figure_eight_pipeline import immutable_export
    record={'schema':'six-three-unboil-H-v1',
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'input_C_candidate':lift['candidate'],'independent_braid':BRAID,
            'initial_C':list(map(str,lift['initial_C'])),
            'construction_J_initial':list(map(str,lift['initial_J'])),
            'variables':'q indeterminate; x=q^N; s=q^k; E*x=q*x*E',
            'rational_adjoint_certificate':str(lift['r']),
            'linear_system_dimensions':list(map(int,lift['system_dimensions'])),
            'inhomogeneous_shifts':list(range(-4,8)),
            'inhomogeneous_coefficients':list(map(str,lift['coefficients'])),
            'inhomogeneous_forcing':str(lift['forcing']),
            'recovered_order':len(lift['operator'])-1,
            'recovered_monic_coefficients':list(map(str,lift['operator'])),
            'checks':checks,'construction_reads_stored_A':False,
            'construction_reads_skein_data':False,'stopped_contraction_restarted':False,
            'proof':'Let cstar be the unique solution of H with four initial values from independently evaluated actual Jones and triangular Habiro inversion. H4(q^k) is nonzero for every k>=0, certified by support. Write B_k(x)=prod_(j=1)^k(x+x^-1-q^j-q^-j). Product reindexing and the checked rational adjoint identity give sum_(j=-4)^7 a_j(x) B_k(q^j*x)=sum_(i=0)^4 H_i(q^(k-i))*r(q^(k-i))*B_(k-i)(x) for every k>=4. The four zero-extension defects give the checked forcing f(x). Sum against cstar(k) through T=N+7, at generic x before specialization. Reindexing cancels H*cstar in the interior; the remaining upper terms involve r(q^j)B_j(x) for T-3<=j<=T. At x=q^N, N>=5, all these B_j vanish and none of the r denominators vanish: j>=N+4, outside r poles j=N,N+1,N+2. Internal removable poles are cancelled before specializing. Each shifted kernel sum equals the forward Habiro transform Jstar(N+j), since B_k(q^(N+j))=0 for k>=N+j. Shift the center by four and homogenize, obtaining monic P12*Jstar=0 for every base N>=1. Exact Ore division proves P12=R5*Astored. Therefore the residual Astored*Jstar satisfies the PROVED recurrence R5. Its five independently calculated initial residuals are zero; the monic R5 coefficients are regular on the full positive orbit. Forward uniqueness proves Astored*Jstar=0 at all positive indices. Actual Jones agrees with Jstar at seven initial colors, evaluated independently, but actual Jones is not assumed to satisfy either recurrence. If Astored annihilates actual Jones, monic regular order-seven uniqueness identifies it with Jstar and triangular Habiro uniqueness identifies actual C with cstar. Conversely, if H annihilates actual C, monic-normalized regular H and the four initials identify actual C=cstar, hence actual J=Jstar and Astored annihilates it. Thus the two actual all-index annihilation assertions are equivalent; neither is proved by this calculation.',
            'actual_identification_missing':'Independently prove J_actual=Jstar or C_actual=cstar; seven initial values without an actual source recurrence do not suffice.',
            'minimality_claimed':False,'lean_certified':False}
    task=digest({'schema':record['schema'],'source':record['source_sha256'],
                 'input':record['input_C_candidate'],'stored_A_revision':checks['stored_A_revision']})
    Store(DEFAULT_DB).put(task,'result',0,record)
    target=immutable_export('six_three_unboil',record)
    print('SAVED',target,'seconds',round(time.time()-started,2),flush=True)
    return record


if __name__=='__main__':solve()
