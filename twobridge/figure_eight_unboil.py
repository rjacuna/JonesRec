"""Reverse the Habiro recipe from the stored 4_1 C candidate.

Construction reads only H. It does not read a Jones operator, longitude
matrix, or the previous C-vector solution. Independent skein verification
uses the previously certified longitude matrix, without recomputing it.
This prototype handles H equivalent to E_k-1, not arbitrary H operators.
"""
import hashlib
import json
import sqlite3
import time
from pathlib import Path
from sage.all import QQ,PolynomialRing,matrix,vector,Knot,BraidGroup

ROOT=Path(__file__).resolve().parents[1]
R=PolynomialRing(QQ,names=('q','x'));K=R.fraction_field()
q,x=map(K,R.gens())


def read_operator(kind):
    with sqlite3.connect((ROOT/'out/jonesrec_ops.sqlite').as_uri()+'?mode=ro',uri=True) as db:
        row=db.execute('SELECT id,ord,coeffs FROM ops WHERE knot=? AND kind=? '
                       'ORDER BY valid DESC,ord ASC,terms ASC,id DESC LIMIT 1',('4_1',kind)).fetchone()
    if row is None:raise ValueError('missing stored operator')
    return {'revision':row[0],'order':row[1],'coefficients':json.loads(row[2])}


def shift(f,n):return K(f(q=q,x=q**n*x))


def construct(candidate=None):
    """Unboil H using universal kernel ratios and a 3x3 exact solve."""
    candidate=read_operator('C') if candidate is None else candidate
    P=PolynomialRing(K,'s');s=P.gen();F=P.fraction_field()
    H=[sum(F(c)*q**e*s**j for b,j,e,c in candidate['coefficients'] if b==i)
       for i in range(candidate['order']+1)]
    if len(H)!=2 or [h/H[-1] for h in H]!=[-1,1]:
        raise ValueError('this reverse construction requires H equivalent to E_k-1')
    # B_k(x)=prod_(j=1)^k(x+x^-1-q^j-q^-j), s=q^k.
    D=(s-x)*(s-1/x)
    plus=s*(x-1)*(x-1/(q*s))/((x-s)*(x-1/q))
    minus=(x-q*s)*(x-1)/((x-q)*(x*s-1))
    # H specifies constant coefficients c(k). Summation by parts asks for
    # a B_k(qx)+b B_k(x)+c B_k(x/q)=B_(k-1)(x)-B_k(x).
    # Since D=-s*(x+x^-1-s-s^-1), the required ratio is -1-s/D.
    polynomials=[P(D*plus),P(D),P(D*minus)]
    target=P(-D-s)
    system=matrix(K,[[p[i] for p in polynomials] for i in range(3)])
    a,b,c=system.solve_right(vector(K,[target[i] for i in range(3)]))
    assert a*plus+b+c*minus==-1-s/D
    forcing=x/(x-1)**2
    assert a+b+c==-1+forcing  # k=0 endpoint, checked separately.
    # Shift the inhomogeneous order-two relation once, so its domain is
    # N>=1. Its forcing is r(qx); then homogenize by E-r(q^2 x)/r(qx).
    second=[shift(c,1),shift(b,1),shift(a,1)]
    ratio=shift(forcing,2)/shift(forcing,1)
    operator=[-ratio*second[0]]
    operator += [shift(second[i-1],1)-ratio*second[i] for i in (1,2)]
    operator += [shift(second[2],1)]
    return {'candidate':candidate,'inhomogeneous':[a,b,c],
            'forcing':forcing,'operator':[f/operator[-1] for f in operator],
            'linear_system_determinant':system.det()}


def kernel(k):
    result=K(1)
    for j in range(1,k+1):result*=x+1/x-q**j-q**(-j)
    return result


def verify_lift(lift):
    """Independent checks; no inference from the candidate's producer flag."""
    operator=lift['operator'];a,b,c=lift['inhomogeneous']
    # Product reindexing proves the kernel-ratio formulas for arbitrary k.
    # These instances additionally detect convention/endpoint corruption.
    for k in range(1,5):
        B=kernel(k)
        assert a*shift(B,1)+b*B+c*shift(B,-1)==kernel(k-1)-B
    assert a+b+c==lift['forcing']-1
    # All-index regularity at x=q^N, N>=1. This finite support certificate
    # isolates a monomial outside finitely many exactly checked collisions.
    from newton_trace_intertwiner import orbit_nonzero
    T=PolynomialRing(QQ,'q').fraction_field();qq=T.gen()
    PS=PolynomialRing(T,'s');s=PS.gen();KS=PS.fraction_field()
    def orbit(f):
        def sub(p):return sum(T(co)*qq**i*(qq*s)**j for (i,j),co in p.dict().items())
        return KS(sub(f.numerator()))/sub(f.denominator())
    regularity={str(i):orbit_nonzero(orbit(f).denominator(),q_power=1)
                for i,f in enumerate(operator)}
    # Check the recovered SINGLE peripheral expression on the empty skein.
    # No scalar generator is extracted from this matrix.
    from skein_store import Store,digest
    from trefoil_pipeline import DEFAULT_DB
    from figure_eight_pipeline import RUN
    from quantum_longitude import FM,M,tm,semilinear_apply
    store=Store(DEFAULT_DB);source=store.get(RUN,'matrix',0)
    if source is None:raise ValueError('independent 4_1 matrix certificate missing')
    E=matrix(FM,source['reduced_E'])
    def transport(f):
        def sub(p):return sum(FM(co)*tm**(-4*i)*M**(2*j) for (i,j),co in p.dict().items())
        return sub(f.numerator())/sub(f.denominator())
    state=vector(FM,[1,0,0]);residual=vector(FM,3)
    for f in operator:
        residual+=transport(f)*state
        state=semilinear_apply(E,state,-1)
    if residual!=0:raise ValueError('recovered operator does not kill the empty skein')
    # Three INITIAL values identify the two solutions of the independently
    # certified order-three recurrence. They are not a finite-prefix proof.
    knot=Knot(BraidGroup(3)([1,-2,1,-2]));initial=[]
    for N in (1,2,3):
        predicted=sum(kernel(k)(q=q,x=q**N) for k in range(N))
        exact=knot.colored_jones_polynomial(N)
        actual=sum(K(co)*q**int(e) for e,co in exact.dict().items())
        if predicted!=actual:raise ValueError('independent Jones initial value mismatch')
        initial.append(str(actual))
    # Only now compare against stored A. This comparison is not the proof.
    stored=read_operator('A')
    coefficients=[sum(K(co)*q**(e-j)*x**j for b,j,e,co in stored['coefficients'] if b==i)
                  for i in range(stored['order']+1)]
    matches=stored['order']==3 and operator==[f/coefficients[-1] for f in coefficients]
    return {'empty_skein_residual':list(map(str,residual)),
            'matrix_sha256':digest(source),'independent_J_initial':initial,
            'orbit_regularity':regularity,'stored_A_revision':stored['revision'],
            'matches_stored_A_up_to_coefficient_unit':matches}


def solve():
    started=time.time();lift=construct();checks=verify_lift(lift)
    from skein_store import Store,digest
    from trefoil_pipeline import DEFAULT_DB
    from figure_eight_pipeline import immutable_export
    record={'schema':'figure-eight-unboil-H-v1',
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'input_C_candidate':lift['candidate'],
            'monic_H':'E_k-1','variables':'q indeterminate, x=q^N',
            'inhomogeneous_coefficients_a_b_c':list(map(str,lift['inhomogeneous'])),
            'inhomogeneous_forcing':str(lift['forcing']),
            'linear_system_determinant':str(lift['linear_system_determinant']),
            'recovered_order':3,'recovered_monic_coefficients':list(map(str,lift['operator'])),
            'checks':checks,'construction_reads_skein_data':False,
            'construction_reads_stored_A':False,'verification_uses_existing_matrix':True,
            'new_longitude_matrix_computed':False,
            'proof':'The generic kernel-ratio identity, proved by product reindexing, gives a B_k(qx)+b B_k(x)+c B_k(x/q)=B_(k-1)(x)-B_k(x) for every k>=1. The separately checked k=0 term is r(x)-1. Summing k=0,...,N telescopes; B_N(q^N)=0, giving a Jstar(N+1)+b Jstar(N)+c Jstar(N-1)=r(q^N) for every N>=2, where Jstar is the forward Habiro transform of c(k)=1. Shifting once and homogenizing proves the recovered monic order-three operator annihilates Jstar for every N>=1. Independent empty-skein reduction proves it annihilates actual J. The orbit certificate proves all its coefficients are regular for N>=1. The three independent initial values and forward uniqueness imply actual J=Jstar at all positive colors. The triangular Habiro kernel has nonzero diagonal B_(N-1)(q^N); hence its coefficient sequence is unique and actual C(k)=1 for every k>=0. Therefore the stored H annihilates actual C, without assuming candidate annihilation.',
            'all_index_C_annihilation_proved_by_reverse_lift':True,
            'minimality_claimed':False,'lean_certified':False}
    task=digest({'schema':record['schema'],'source_sha256':record['source_sha256'],
                 'input':record['input_C_candidate'],'matrix':checks['matrix_sha256']})
    Store(DEFAULT_DB).put(task,'result',0,record)
    target=immutable_export('figure_eight_unboil',record)
    print('PASS reverse Habiro lift; exact empty-skein identity; all-index regularity; '
          'three independent initial values; stored A comparison',checks['matches_stored_A_up_to_coefficient_unit'],flush=True)
    print('SAVED',target,'seconds',round(time.time()-started,2),flush=True)
    return record


if __name__=='__main__':solve()
