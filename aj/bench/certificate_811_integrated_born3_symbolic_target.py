"""Actual born3 bounded target on its separate formal-X2 n2 source box.

Retain all first-axis lower/terminal/new-k1 child terms, then use the actual
first primitive and its invariant11. The joint-born target stays a true k2=n
endpoint row; it is not padded across this box or across the old k3 box.
"""
import json,sys,time
from functools import lru_cache
from math import prod
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_axis_reduction import reduce_first_axis
from certificate_811_component4_firstaxis import reduce_top_axis
from certificate_811_fullincident_firstaxis import reduce_upper


def main():
    start=time.perf_counter();F=GF(1000003);v=F(4);n=2;N=v**n
    PK=PolynomialRing(F,'X2');K=PK.fraction_field();Y=K(PK.gen())
    P=PolynomialRing(K,'X1');X=P.gen();L=P.fraction_field()
    q=load(str(OUT/'fullincident_boundary13_quotient_formal.sobj'))
    births=load(str(OUT/'actual_integrated_birth_strata.sobj'))
    source=next(s for s in births['strata'] if set(s['born_axes'])=={2})
    lattice=load(str(OUT/'actual_integrated_birth_target_lattice_n2_3.sobj'))['strata'][0]
    ledger=load(str(OUT/'actual_second_finite_sum_ledger_n2.sobj'));weights=ledger['raw_weights']
    @lru_cache(None)
    def qi(m):return (v**m-v**(-m))/(v-v**(-1))
    @lru_cache(None)
    def fac(m):return prod((qi(i) for i in range(1,m+1)),start=F(1))
    def ratio(i,x):A=v**(2*(n+i));return L(A*x-1)/(A-x)
    def weight(i,x):return v*L(v**(2*i)*N**2-x)/(v**(2*i+2)*N**2*x-1)
    def prefix(a,es,d):
        current=L(1);readout=L(0)
        for r in range(d):
            readout+=current
            tau=L(F(-1)**a*v**(4*a)*(N*v**r)**(2*a)*qi(2*n+2*r+5)/qi(2*n+2*r+3))
            for x in es:tau*=ratio(r+2,x)
            current*=tau
        return vector(L,[1,readout])
    def born_weight(d,t):
        return F(-1)**(t-1)*fac(d-t)/prod((qi(n+i)**2 for i in range(2,t+1)),start=F(1))/prod((qi(2*n+i) for i in range(3,d+t+2)),start=F(1))
    @lru_cache(None)
    def tail(a,d,ts,old):
        ans=L(0)
        for s in range(max(ts),d+1):
            z=L(F(-1)**(a*(s-1))*v**(a*(s*s+s-2))*N**(2*a*(s-1))*qi(2*n+2*s+1)/qi(2*n+3))
            for t in ts:z*=prod((qi(2*n+i) for i in range(3,s+t+1)),start=F(1))/fac(s-t)
            for x in old:
                for i in range(2,s+1):z*=ratio(i,x)
            ans+=z
        return ans
    forcing=vector(L,4);child=K(0)
    for d in range(1,14):
        outside=L(v**(-4*n*d-2*d*d-4*d)*qi(n+1)/qi(n+d+1))
        first_weight=prod((weight(i,L(X)) for i in range(1,d+1)),start=L(1))
        second_weight=prod((weight(i,L(Y)) for i in range(1,d+1)),start=L(1))
        positive=prefix(2,(L(X),),d);negative=prefix(-1,(L(X),L(Y)),d)
        local=vector(L,4)
        for t3 in range(1,d+1):
            factor=outside*first_weight*second_weight*born_weight(d,t3)*tail(2,d,(t3,),(L(Y),))*tail(-3,d,(t3,),())
            local+=factor*vector(L,[a*b for a in positive for b in negative])
        forcing+=L(weights[d])*local
        for t1 in range(1,d+1):
            for t3 in range(1,d+1):
                factor=outside*second_weight*born_weight(d,t1)*born_weight(d,t3)
                factor*=tail(2,d,(t1,),())*tail(-1,d,(t1,),(L(Y),))*tail(2,d,(t3,),(L(Y),))*tail(-3,d,(t3,),())
                if factor.numerator().degree()>0 or factor.denominator().degree()>0:raise ArithmeticError('born13 child retains first index')
                child+=weights[d]*K(factor.numerator()[0])/factor.denominator()[0]
        save(dict(first_forcing=forcing,new_first_child=child,completed_offset=d,partial=d<13),str(OUT/'actual_integrated_born3_symbolic_target_n2_prefix.sobj'))
        print(json.dumps(dict(phase='actual_born3_symbolic_offset',offset=d,seconds=time.perf_counter()-start)),flush=True)
    def coeff(c):
        def pol(a):
            out=PK(0)
            for (aa,b,yy,zz),z in a.dict().items():out+=F(z)*v**aa*N**b*Y**yy
            return out
        return K(pol(c.numerator()))/pol(c.denominator())
    def original(f):return L(P([coeff(c) for c in f.numerator().list()]))/P([coeff(c) for c in f.denominator().list()])
    M=q['incident_connection'].apply_map(original).change_ring(L)
    B=q['incident_basis'].apply_map(original).change_ring(L)
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    def at(f,x):
        if not f.denominator()(x):raise ArithmeticError('actual born3 symbolic first original guard fails')
        return K(f.numerator()(x))/f.denominator()(x)
    flux=vector(L,4);local=[]
    for i in range(4):
        f=forcing[i]-sum((shift(flux[j])*M[j,i] for j in range(i)),L(0))
        if i==0:record=reduce_first_axis(f,M[i,i],v,N,Y,14)
        elif i==1:record=reduce_top_axis(f,M[i,i],v,N,14)
        else:record=reduce_upper(f,M[i,i],v,N,Y,14,keep_self=True,retain_linear=i==3,double_zero=i==3)
        flux[i]=record['flux'];local+=list(record['remainder'])
    if forcing!=flux.apply_map(shift)*M-flux+vector(L,local)*B:raise ArithmeticError('actual born3 symbolic original source replay fails')
    cs=vector(K,local)
    Epos=matrix(K,[[-1/v/(v-1/v),v/(v-1/v)],[0,v**4*N**2*qi(2*n+3)]])
    negative_lower=-K(v**6*N**4-1)/(v**4*N**2*(v**2*N**2-Y))
    Elow=Epos.tensor_product(matrix(K,[[1],[negative_lower]]))
    lower=-(vector(K,[at(f,F(1)) for f in flux])*Elow)
    # Canonical first upper is contracted before X1=N². Source0 ratios use
    # single-term positive and negative channels, with the child label removed.
    hnn=F(-1)**n/(fac(n)**2*fac(2*n+1));U=F(-1)**(n+1)*fac(2*n+2)/fac(n+1)**2
    pos=[v**(-4*n-4)/qi(2*n+3)*fac(2*n+1),fac(2*n+1)]
    # Negative two-index j=n divided by its j=n+1 term. The remaining
    # incident factorial ratio is qn(n+1-k2)/qn(n+1+k2); keep its sign.
    negative_source_over_top=-K(v**2*N**2)*(v**2*N**2-Y)/(qi(2*n+3)*(v**2*N**2*Y-1))
    neg=[negative_source_over_top*fac(2*n+1), K(fac(2*n+1))]
    endpoint=vector(K,[K(a)*b*hnn/U for a in pos for b in neg])
    upper=vector(K,[at(f,N**2) for f in flux.apply_map(shift)*M]).dot_product(endpoint)
    affine=vector(K,list(cs)+list(lower)+[child+upper])
    def network(f):
        def pol(a):
            out=PK(0)
            for (aa,b,k1,k2,k3),z in a.dict().items():
                if k2%2:raise ArithmeticError('actual born3 source coefficient has unsquared remaining index')
                out+=F(z)*v**aa*N**b*Y**(k2//2)
            return out
        return K(pol(f.numerator()))/pol(f.denominator())
    E=source['elimination_embedding'].apply_map(network).change_ring(K)
    reduced=affine*E;reachable=source['readout_reachable_indices']
    if any(reduced[i] for i in range(len(reduced)) if i not in reachable):raise ArithmeticError('actual born3 symbolic target leaves invariant11')
    target11=vector(K,[reduced[i] for i in reachable]);transport11=source['readout_transports'][1].apply_map(network).change_ring(K)
    def ev(f,y):
        den=f.denominator()(y)
        if not den:raise ArithmeticError('actual born3 symbolic lattice denominator fails')
        return F(f.numerator()(y))/den
    comparisons=0
    for saved in lattice['target_rows']:
        y=v**(2*saved['indices'][1])
        if vector(F,[ev(c,y) for c in reduced])!=saved['reduced_target']:raise ArithmeticError('actual born3 symbolic coefficient differs from independent lattice row')
        comparisons+=len(reduced)
    report=dict(status='actual_born3_symbolic_bounded_target11_replayed',n=n,v=int(v),N=int(N),prime=int(F.characteristic()),formal_variable='X2',
                completed_offsets=13,original_first_source_exact_rational_replays=4,
                independent_actual_lattice_coefficient_comparisons=comparisons,
                target11_support=[i for i,f in enumerate(target11) if f],
                target11_profiles=[dict(numerator_degree=int(f.numerator().degree()),denominator_degree=int(f.denominator().degree())) for f in target11],
                original_lower_first_flux_and_actual_child_shell_retained=True,
                canonical_first_terminal_coefficient=str(upper),
                actual_domain='born3 source11 on0<=k2<=n; born23 only at endpoint k2=n',
                no_interpolation_or_independence_premise=True,characteristic_zero=False,
                kernel_source_binding_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,first_forcing=forcing,first_flux=flux,full_affine_target=affine,reduced_target=reduced,
              born3_target11=target11,born3_index_transport11=transport11,report=report),str(OUT/'actual_integrated_born3_symbolic_target_n2.sobj'))
    (OUT/'actual_integrated_born3_symbolic_target_n2.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
