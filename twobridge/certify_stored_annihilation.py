"""Certify stored Ahat in Ann J from geometric finite trace data.

sage -python twobridge/certify_stored_annihilation.py --regress
sage -python twobridge/certify_stored_annihilation.py --knot 6_3 --presentation 13 5 --braid 1 -2 1 -2 -2 1
sage -python twobridge/certify_stored_annihilation.py --knot NAME --trace TRACE.json

Every proof computation is exact. Geometric kernels, orbit rows, actual
trace prefixes, adjoint coefficients and checks are immutable checkpoints.
No finite-parameter vanishing or cancellation of a left factor is accepted.
"""
import argparse
import hashlib
import json
from math import prod
from pathlib import Path
from sage.all import QQ, PolynomialRing, vector
from annihilation_inputs import load, stored_operator
from annihilation_trace import ForwardTrace, ore_product, ore_divide
from kernel_pole_unboil import PoleUnboiler
from newton_trace_intertwiner import check_uniform_Newton_identity, orbit_nonzero
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export
from annihilation_checks import implementation_manifest,preserve_sources,milestone,orbit_rows,upper_endpoint_certificate
from annihilation_division_crt import reconstruct_division,exact_product_with_remainder


from certification_progress import stage

CERTIFICATE_SCHEMA = 'stored-A-geometric-residual-certificate-v3'


def source_hashes():
    return implementation_manifest()


def certify_h(trace,stored,store,task,witness=None):
    S=ForwardTrace(trace['U_polynomial_in_z'],trace['initial'])
    S.verify_transition();check_uniform_Newton_identity()
    H=[sum(S.K(c)*S.q**e*S.s**j for i,j,e,c in stored['coefficients'] if i==b)
       for b in range(stored['order']+1)]
    old=store.get(task,'H_certificate',0)
    if old is not None:return S,H,old
    print('TRACE',trace['knot'],'rank',S.r,'degree',S.m,'forward dimension',S.n,flush=True)
    saved=None
    if witness:
        candidate=json.loads(Path(witness).read_text())
        if candidate['stored_H']!=stored:raise ValueError('left-multiple witness binds a different stored H')
        store.put(task,'candidate_witness',digest(candidate),candidate)
        R=list(map(S.K,candidate['left_multiplier']))
        saved=candidate.get('orbit_witness')
        if saved is None and candidate.get('parent'):
            saved=[store.get(candidate['parent'],'orbit',j) for j in range(len(R))]
            if any(r is None for r in saved):saved=None
    else:R=S.left_multiple(H,store,task,lambda s:print(s,flush=True))
    if not R or not R[-1]:raise ValueError('zero multiplier')
    saved=orbit_rows(S,H,R,store,task,saved)
    P=ore_product(R,H,S.shift,S.K(0))
    print('PASS polynomial orbit chain and dependence',flush=True)
    def check_regularity():
        out={'R_leading':S.regular(R[-1],nonzero=True),
             # We propagate D=H C using R, never solve H for C. H must be
             # defined on the orbit, but its leading numerator may vanish.
             'H_leading':S.regular(H[-1]),
             'trace_beta':S.regular(S.beta,nonzero=True)}
        den={str(c.denominator()):c for c in S.T.list()+R+H}
        out['coefficient_denominators']={name:S.regular(c) for name,c in den.items()}
        return out
    regularity=milestone(store,task,'H_regularity',{'R':list(map(str,R)),'H':list(map(str,H))},check_regularity)
    d=len(R)-1
    prefix=S.prefix(max(stored['order'],d+stored['order']),store,task)
    residuals=[]
    for k in range(d):
        residual=sum(S.at(c,k)*prefix[k+i][0] for i,c in enumerate(H))
        if residual:raise ValueError('actual H C initial residual is nonzero at %s'%k)
        residuals.append(str(residual))
    # Even order-zero R requires its checked nowhere-zero coefficient.
    result={'R':list(map(str,R)),'R_order':d,'R_H':list(map(str,P)),
            'R_H_observation_zero':True,'orbit_witness':saved,'regularity':regularity,
            'actual_C_initial_residuals':residuals,'actual_C_initial_residual_range':[0,d-1],
            'stored_H_annihilates_actual_C':True,
            'proof':'The original trace equation implies the verified forward transition. R H kills its observation for every state. Its coefficients are regular and R leading is nowhere zero on k>=0. The required initial residuals were computed from the original trace equation with zero extension, without using H. Forward induction proves H C=0.'}
    store.put(task,'checked_left_multiple',digest(list(map(str,R))),list(map(str,R)))
    store.put(task,'H_certificate',0,result)
    return S,H,result


def to_q(c,S,Q):
    """Descend QQ(t) to QQ(q), q=t^-4; reject any incompatible exponent."""
    c=S.base(c);q=Q.gen()
    # A rational function need not have separately divisible exponents after
    # normalization. Shift by the numerator residue class before descending.
    numerator,denominator=c.numerator(),c.denominator()
    if not numerator:return Q(0)
    a=min(numerator.dict());b=min(denominator.dict())
    if (a-b)%4 or any((int(e)-a)%4 for e in numerator.dict()) or any((int(e)-b)%4 for e in denominator.dict()):
        raise ValueError('scalar trace coefficient does not descend to q=t^-4')
    def sub(p,lo):return sum(Q(v)*q**(-(int(e)-lo)//4) for e,v in p.dict().items())
    return q**(-(a-b)//4)*sub(numerator,a)/sub(denominator,b)


def unboil(stored,seeds,store,task):
    B=PolynomialRing(QQ,names=('q','x'));K=B.fraction_field();q,x=map(K,B.gens())
    shift=lambda c,j=1:K(c)(x=q**j*x)
    u=PoleUnboiler(K,q,x,stored['coefficients'],stored['order'])
    coeff=u.decompose(load=lambda j:store.get(task,'adjoint_coefficient',j),
                      save=lambda j,c:store.put(task,'adjoint_coefficient',j,c),
                      progress=lambda j,c:print('ADJOINT coefficient',j,flush=True))
    u.verify(coeff)
    PS=PolynomialRing(K,'s');F=PS.fraction_field();s=F.gen()
    H=[sum(F(c)*q**e*s**j for i,j,e,c in stored['coefficients'] if i==b) for b in range(u.d+1)]
    r=1/(s**u.a*prod((s-q**j*x for j in range(u.m)),start=F(1)))
    # Independent full rational identity, not only producer residue checks.
    ratios={0:F(1)}
    plus=lambda xx:s*(xx-1)*(xx-1/(q*s))/((xx-s)*(xx-1/q))
    minus=lambda xx:(xx-q*s)*(xx-1)/((xx-q)*(xx*s-1))
    for j in range(1,u.positive+1):ratios[j]=ratios[j-1]*plus(q**(j-1)*x)
    for j in range(1,u.negative+1):ratios[-j]=ratios[1-j]*minus(q**(1-j)*x)
    target=F(0);back=F(1)
    for i,h in enumerate(H):
        if i:back*=x+1/x-s/q**(i-1)-q**(i-1)/s
        target+=h(s=s/q**i)*r(s=s/q**i)/back
    if sum(c*ratios[j] for j,c in zip(range(-u.negative,u.positive+1),coeff))!=target:
        raise ValueError('independent full adjoint identity failed')
    forcing=K(0);bk=K(1);boundary=[]
    for k,c in enumerate(seeds):
        if k:bk*=x+1/x-q**k-q**-k
        term=K(0);back=K(1)
        for i,h in enumerate(H):
            if i:back*=x+1/x-q**(k-i+1)-q**(-k+i-1)
            if i>k:term+=K(h(s=q**(k-i))*r(s=q**(k-i)))*bk*K(c)/back
        boundary.append(str(term));forcing+=term
    forward=[shift(c,u.negative) for c in coeff];f=shift(forcing,u.negative)
    operator=ore_product([-shift(f)/f,K(1)],forward,shift,K(0)) if f else forward
    if not operator or not operator[-1]:raise ValueError('zero transported operator')
    operator=[c/operator[-1] for c in operator]
    result={'s_power':u.a,'finite_poles':u.m,'adjoint_weight':str(r),
            'inhomogeneous_shifts':list(range(-u.negative,u.positive+1)),
            'inhomogeneous_coefficients':list(map(str,coeff)),
            'initial_C':list(map(str,seeds)),'lower_endpoint_terms':boundary,
            'forcing':str(forcing),'operator':list(map(str,operator)),
            'full_rational_adjoint_verified':True,
            'upper_endpoint_argument':{'center_shift':u.negative,'largest_J_shift':u.positive,
                'upper_sum_cutoff':'T=center+positive','smallest_upper_index':'T-d+1=center+m+1',
                'pole_indices':'center,...,center+m-1','upper_terms_vanish_after_cancellation':True},
            'P_annihilates_actual_J_by_Habiro_transport':True}
    result['upper_endpoint_checked_lemma']=upper_endpoint_certificate(u.d,u.m,u.positive,u.negative)
    store.put(task,'transport',0,result)
    return K,q,x,operator,result


def certify_a(S,stored,K,q,x,P,store,task,quotient=None):
    shift=lambda c,j=1:K(c)(x=q**j*x)
    # Database A acts on F(n)=J(n+1); x=q^N=q^(n+1).
    A=[sum(K(c)*q**(e-j)*x**j for i,j,e,c in stored['coefficients'] if i==b)
       for b in range(stored['order']+1)]
    unit=A[-1];A=[c/unit for c in A]
    if quotient is None:R,remainder=reconstruct_division(P,A,store,task)
    else:R,remainder=list(map(K,quotient)),[]
    if not R or not R[-1]:raise ValueError('invalid Jones quotient')
    if any(remainder):raise ValueError('transported P is not a left multiple of stored A')
    if not exact_product_with_remainder(P,A,R,[]):raise ValueError('Ore product replay failed')
    # Substitute x=q*s to represent all positive colors N=k+1.
    Q=PolynomialRing(QQ,'q').fraction_field();qq=Q.gen();PS=PolynomialRing(Q,'s');ss=PS.gen();F=PS.fraction_field()
    def orbit(c,nonzero=False):
        c=K(c)
        def sub(p):return sum(Q(a)*qq**(i+j)*ss**j for (i,j),a in p.dict().items())
        value=F(sub(c.numerator()))/sub(c.denominator())
        out={'denominator':orbit_nonzero(value.denominator(),1)}
        if nonzero:out['numerator']=orbit_nonzero(value.numerator(),1)
        return out
    regularity={'R_leading':orbit(R[-1],True),'stored_A_unit':orbit(unit,True),
                'coefficients':{name:[orbit(c) for c in op] for name,op in [('P',P),('R',R),('A',A)]}}
    d=len(R)-1;needed=d+len(A)-1
    vectors=S.prefix(max(needed,1),store,task)
    C=[to_q(v[0],S,Q) for v in vectors]
    J=[]
    for N in range(1,needed+1):
        bk=Q(1);value=Q(0)
        for k in range(N):
            if k:bk*=qq**N+qq**-N-qq**k-qq**-k
            value+=bk*C[k]
        J.append(value)
    def at(c,N):
        c=K(c)
        def sub(p):return sum(Q(a)*qq**(i+N*j) for (i,j),a in p.dict().items())
        return sub(c.numerator())/sub(c.denominator())
    residuals=[]
    for N in range(1,d+1):
        value=sum(at(c,N)*J[N+i-1] for i,c in enumerate(A))
        if value:raise ValueError('actual stored A J initial residual nonzero at color %s'%N)
        residuals.append(str(value))
    result={'monic_A':list(map(str,A)),'stored_A_unit':str(unit),'R':list(map(str,R)),
            'R_order':d,'P_order':len(P)-1,'exact_Ore_factorization':True,
            'regularity':regularity,'actual_J_prefix':list(map(str,J)),
            'actual_A_J_initial_residuals':residuals,'actual_A_J_initial_color_range':[1,d],
            'stored_A_annihilates_actual_J':True,
            'proof':'H annihilates actual C. The checked adjoint and lower/upper endpoint argument transport this to P annihilating actual J. Exact Ore division gives P=R A_monic. The residual A_monic J satisfies R. Orbit regularity and its exact initial zeros prove all-index vanishing by induction. The stored leading unit is everywhere defined and nonzero, so the actual stored A also annihilates J(n+1).'}
    store.put(task,'A_certificate',0,result)
    return result


def run(knot,presentation=None,braid=None,manifest=None,witness=None,max_states=None,
        *,H_revision=None,A_revision=None):
    store=Store(DEFAULT_DB);trace=load(knot,presentation,braid,manifest,max_states)
    H=stored_operator(knot,'C',revision=H_revision)
    A=stored_operator(knot,'A',revision=A_revision)
    design={'schema':CERTIFICATE_SCHEMA,'knot':knot,
            'trace':trace,'stored_H':H,'stored_A':A,'sources':source_hashes()}
    if witness:design['witness_sha256']=digest(json.loads(Path(witness).read_text()))
    task=digest(design);store.put(task,'input',0,design)
    preserve_sources(store,task,design['sources'])
    print('CERTIFICATE TASK',knot,task,flush=True)
    old=store.get(task,'result',0)
    if old is not None:
        print('REUSED completed certificate',knot,flush=True)
        return old
    with stage('H_annihilation_and_initial_values'):
        S,HH,hcert=certify_h(trace,H,store,task,witness)
    Q=PolynomialRing(QQ,'q').fraction_field()
    seeds=[to_q(v[0],S,Q) for v in S.prefix(H['order'],store,task)]
    transport=store.get(task,'transport',0)
    if transport is None:
        with stage('Habiro_transport_and_endpoints'):
            K,q,x,P,transport=unboil(H,seeds,store,task)
    else:
        B=PolynomialRing(QQ,names=('q','x'));K=B.fraction_field();q,x=map(K,B.gens())
        P=list(map(K,transport['operator']))
    acert=store.get(task,'A_certificate',0)
    if acert is None:
        with stage('A_division_residual_and_initial_values'):
            acert=certify_a(S,A,K,q,x,P,store,task)
    result={'schema':design['schema'],'task':task,'design':design,
            'H_certificate':hcert,'Habiro_transport':transport,'A_certificate':acert,
            'stored_A_in_Ann_J':True,'symbolic_t_and_q':True,'lean_certified':False,
            'geometric_provenance_scope':trace['geometric_provenance_scope'],
            'indexing':'stored A acts on F(n)=J(n+1), n>=0; x=q^(n+1)',
            'no_left_factor_cancelled':True,'initials_computed_without_stored_recurrences':True,
            'geometric_kernel_evaluation_is_input_assumption':True}
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('stored_A_'+knot+'_geometric',result),flush=True)
    print('PASS',knot,'stored A in Ann J; H multiplier order',hcert['R_order'],
          'Jones multiplier order',acert['R_order'],flush=True)
    return result


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--regress',action='store_true');ap.add_argument('--knot')
    ap.add_argument('--trace',dest='manifest');ap.add_argument('--presentation',type=int,nargs=2)
    ap.add_argument('--braid',type=int,nargs='+');ap.add_argument('--witness')
    ap.add_argument('--max-states',type=int,default=None)
    a=vars(ap.parse_args());regress=a.pop('regress')
    if regress:
        if a['knot'] or a['manifest']:ap.error('--regress cannot be combined with --knot or --trace')
        for knot in ('3_1','4_1','5_1','5_2'):
            witness=(ROOT/'aj/data/cinquefoil_H_cyclic_d4eb593f5516afdd.json' if knot=='5_1' else None)
            run(knot,witness=witness)
    else:
        if not a['knot']:ap.error('--knot or --regress required')
        run(**a)


if __name__=='__main__':main()
