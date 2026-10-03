"""Actual born2 bounded-shell target with X3 formal at the n2 fiber.

Constructs the actual raw bounded coefficients, reduces its first index, keeps
lower/terminal/new-k1 child terms, then maps target12 to actual terminal12.
Three independently saved actual-lattice rational rows validate the lift.
No interpolation or independent quotient-zero condition is used.
"""
import json,sys,time
from functools import lru_cache
from math import prod
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_component4_firstaxis import reduce_top_axis
from certificate_811_fullincident_firstaxis import reduce_upper


def main():
    start=time.perf_counter();F=GF(1000003);v=F(4);n=2;N=v**n
    PK=PolynomialRing(F,'X3');K=PK.fraction_field();Z=K(PK.gen())
    P=PolynomialRing(K,'X1');X=P.gen();L=P.fraction_field()
    q=load(str(OUT/'fullincident_boundary13_quotient_formal.sobj'))
    births=load(str(OUT/'actual_integrated_birth_strata.sobj'))
    source=next(s for s in births['strata'] if set(s['born_axes'])=={1})
    lattice=load(str(OUT/'actual_integrated_birth_target_lattice_n2_2.sobj'))['strata'][0]
    bridge=load(str(OUT/'actual_integrated_birth_terminal_bridge.sobj'))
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
    forcing=vector(L,4);child=vector(K,2)
    for d in range(1,14):
        outside=L(v**(-4*n*d-2*d*d-4*d)*qi(n+1)/qi(n+d+1))
        first_weight=prod((weight(i,L(X)) for i in range(1,d+1)),start=L(1))
        third_weight=prod((weight(i,L(Z)) for i in range(1,d+1)),start=L(1))
        positive=prefix(2,(L(X),),d);last=prefix(-3,(L(Z),),d)
        local=vector(L,4)
        for t2 in range(1,d+1):
            factor=outside*first_weight*third_weight*born_weight(d,t2)*tail(-1,d,(t2,),(L(X),))*tail(2,d,(t2,),(L(Z),))
            local+=factor*vector(L,[a*b for a in positive for b in last])
        forcing+=L(weights[d])*local
        for t1 in range(1,d+1):
            for t2 in range(1,d+1):
                factor=outside*third_weight*born_weight(d,t1)*born_weight(d,t2)
                factor*=tail(2,d,(t1,),())*tail(-1,d,(t1,t2),())*tail(2,d,(t2,),(L(Z),))
                for j,f in enumerate(factor*last):
                    if f.numerator().degree()>0 or f.denominator().degree()>0:raise ArithmeticError('born12 child retains first index')
                    child[j]+=weights[d]*K(f.numerator()[0])/f.denominator()[0]
        save(dict(first_forcing=forcing,new_first_child=child,completed_offset=d,partial=d<13),str(OUT/'actual_integrated_born2_symbolic_target_n2_prefix.sobj'))
        print(json.dumps(dict(phase='actual_born2_symbolic_offset',offset=d,seconds=time.perf_counter()-start)),flush=True)
    def coeff(c):
        xs=[v,N,F(1),F(1)];return F(c.numerator().change_ring(F)(*xs))/c.denominator().change_ring(F)(*xs)
    def original(f):
        return L(P([coeff(c) for c in f.numerator().list()]))/P([coeff(c) for c in f.denominator().list()])
    M=q['incident_connection'].matrix_from_rows_and_columns([1,3],[1,3]).apply_map(original).change_ring(L)
    B=q['incident_basis'].matrix_from_rows_and_columns([2,3,4,8,9,10,11,12],[1,3]).apply_map(original).change_ring(L)
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    def at(f,x):
        if not f.denominator()(x):raise ArithmeticError('actual born2 symbolic first original guard fails')
        return K(f.numerator()(x))/f.denominator()(x)
    cs=vector(K,16);flux=matrix(L,2,2)
    for t in range(2):
        row=vector(L,[forcing[i*2+t] for i in range(2)])
        low=reduce_top_axis(row[0],M[0,0],v,N,14);flux[t,0]=low['flux']
        top=reduce_upper(row[1]-shift(flux[t,0])*M[0,1],M[1,1],v,N,F(1),14,keep_self=True,retain_linear=True,double_zero=True)
        flux[t,1]=top['flux'];local=list(low['remainder'])+list(top['remainder'])
        if row!=flux.row(t).apply_map(shift)*M-flux.row(t)+vector(L,local)*B:raise ArithmeticError('actual born2 symbolic original source replay fails')
        for j,c in enumerate(local):cs[2*j+t]=K(c)
    Epos=matrix(F,[[-1/v/(v-1/v),v/(v-1/v)],[0,v**4*N**2*qi(2*n+3)]])
    lower=vector(K,4)
    for t in range(2):
        rr=vector(K,[at(f,1) for f in flux.row(t)])*Epos.change_ring(K)
        for j,c in enumerate(rr):lower[2*j+t]=-c
    U=F(-1)**(n+1)*fac(2*n+2)/fac(n+1)**2;hnn=F(-1)**n/(fac(n)**2*fac(2*n+1))
    endpoint=vector(F,[v**(-4*n-4)*qi(2*n+1)/qi(2*n+3)*fac(2*n)*fac(2*n+1),fac(2*n+1)**2])*hnn/U
    upper=vector(K,[vector(K,[at(f,N**2) for f in flux.row(t).apply_map(shift)*M]).dot_product(endpoint) for t in range(2)])
    affine=vector(K,list(cs)+list(lower)+list(child+upper))
    # This primitive embedding has no remaining-index dependence. Verify that
    # literal property before evaluating its old coefficient field.
    def primitive(f):
        if any(e[4] for e in list(f.numerator().dict())+list(f.denominator().dict())):
            raise ArithmeticError('born2 first primitive unexpectedly depends on remaining index')
        xs=[v,N,F(1),F(1),F(1)];return F(f.numerator().change_ring(F)(*xs))/f.denominator().change_ring(F)(*xs)
    E=source['elimination_embedding'].apply_map(primitive).change_ring(K)
    reduced=affine*E;positions={old:i for i,old in enumerate(lattice['target_rows'][0]['retained_indices'])}
    selected=bridge['born2_selected_affine_indices']; row12=vector(K,[reduced[positions[i]] for i in selected])
    omitted=[i for i in range(len(reduced)) if i not in {positions[j] for j in selected} and reduced[i]]
    if omitted:raise ArithmeticError(('actual born2 symbolic target outside bridged12',omitted))
    def bridge_coeff(f):
        def pol(a):return PK({int(e[3]):sum((F(c)*v**e1[0]*N**e1[1] for e1,c in a.dict().items() if e1[3]==e[3]),F(0)) for e in a.dict()})
        return K(pol(f.numerator()))/pol(f.denominator())
    terminal=row12*bridge['born2_to_terminal12'].apply_map(bridge_coeff).change_ring(K)
    def ev(f,z):
        den=f.denominator()(z)
        if not den:raise ArithmeticError('actual born2 symbolic lattice denominator fails')
        return F(f.numerator()(z))/den
    comparisons=0
    for saved in lattice['target_rows']:
        z=v**(2*saved['indices'][2])
        if vector(F,[ev(c,z) for c in reduced])!=saved['reduced_target']:
            raise ArithmeticError('actual born2 symbolic coefficient lift differs from independent lattice row')
        comparisons+=len(reduced)
    def profile(f):return dict(numerator_degree=int(f.numerator().degree()),denominator_degree=int(f.denominator().degree()),original_denominator=list(map(int,f.denominator().list())))
    report=dict(status='actual_born2_symbolic_bounded_target_to_terminal12_replayed',n=n,v=int(v),N=int(N),prime=int(F.characteristic()),formal_variable='X3',
                completed_offsets=13,original_first_source_exact_rational_replays=2,
                independent_actual_lattice_coefficient_comparisons=comparisons,
                terminal12_target_support=[i for i,f in enumerate(terminal) if f],
                terminal12_target_profiles=[profile(f) for f in terminal],
                original_lower_first_flux_and_actual_child_shell_retained=True,
                canonical_first_terminal_coefficients=list(map(str,upper)),
                no_interpolation_or_independence_premise=True,characteristic_zero=False,
                kernel_source_binding_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,first_forcing=forcing,first_flux=flux,full_affine_target=affine,reduced_target=reduced,
              bridged_born2_target12=row12,actual_terminal12_target=terminal,report=report),str(OUT/'actual_integrated_born2_symbolic_target_n2.sobj'))
    (OUT/'actual_integrated_born2_symbolic_target_n2.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
