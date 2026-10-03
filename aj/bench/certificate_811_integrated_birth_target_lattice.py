"""Actual bounded born-shell target rows in integrated8/11/4 source modules.

On the actual n2 lattice, retain the old k1-box rational forcing, its lower
flux, cancelled terminal value and the disjoint new-k1 child shell. The
first-axis primitive embedding is applied only after those terms are assembled.
No baseline color circuit is substituted for the actual bounded shell.
"""
import argparse,json,sys,time
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_network import evaluator
from certificate_811_axis_reduction import reduce_first_axis
from certificate_811_component4_firstaxis import reduce_top_axis
from certificate_811_fullincident_firstaxis import reduce_upper


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--n',type=int,default=2)
    ap.add_argument('--subset',choices=['2','3','23','all'],default='all');args=ap.parse_args()
    start=time.perf_counter(); n=args.n; F=GF(1000003);v=F(4);N=v**n
    q=load(str(OUT/'fullincident_boundary13_quotient_formal.sobj'))
    source=load(str(OUT/'actual_integrated_birth_strata.sobj'))
    ledger=load(str(OUT/('actual_second_finite_sum_ledger_n'+str(n)+'.sobj')))
    weights=ledger['raw_weights']; _,ch,_=evaluator(v,include_channels=True)
    R=PolynomialRing(F,'X1');X=R.gen();L=R.fraction_field()
    edges=[(0,),(0,1),(1,2),(2,)]; alphas=[2,-1,2,-3]
    @lru_cache(None)
    def qi(m): return (v**m-v**(-m))/(v-v**(-1))
    @lru_cache(None)
    def fac(m): return prod((qi(i) for i in range(1,m+1)),start=F(1))
    def h(m,k): return F(-1)**k*fac(m-k)/(fac(k)**2*fac(m+k+1))
    def scale(m): return v**(-2*m*(m+2))/qi(m+1)
    def top(a,m,ks):
        j=m+1
        return F(-1)**(a*j)*v**(a*j*(j+1))*qi(2*j+1)*prod((fac(j+k)/fac(j-k) for k in ks),start=F(1))
    U=F(-1)**(n+1)*fac(2*n+2)/fac(n+1)**2
    def ratio(i,x):
        A=v**(2*(n+i)); return L(A*x-1)/(A-x)
    def first_embed(f,k2):
        def coefficient(c):
            xs=[v,N,v**(2*k2),F(1)]
            return F(c.numerator().change_ring(F)(*xs))/c.denominator().change_ring(F)(*xs)
        return L(R([coefficient(c) for c in f.numerator().list()]))/R([coefficient(c) for c in f.denominator().list()])
    def at(f,x):
        if not f.denominator()(x): raise ArithmeticError('actual born first-source original guard fails')
        return F(f.numerator()(x))/f.denominator()(x)
    def shift(f): return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    def ev_network(f,ks):
        xs=[v,N]+[v**k for k in ks]; den=f.denominator().change_ring(F)(*xs)
        if not den: raise ArithmeticError('actual born integrated embedding guard fails')
        return F(f.numerator().change_ring(F)(*xs))/den
    def unforced_prefix(a,es,r,oldx):
        cumulative=L(1); readout=L(0)
        for d in range(r):
            readout+=cumulative
            tau=F(-1)**a*v**(4*a)*(N*v**d)**(2*a)*qi(2*n+2*d+5)/qi(2*n+2*d+3)
            for k in es: tau*=ratio(d+2,oldx[k])
            cumulative*=tau
        return vector(L,[1,readout])
    def atom(S,m,ks):
        ss=vector(F,[1])
        for a,es in zip(alphas,edges):
            old=[ks[i] for i in es if i not in S]
            vals=[top(a,m,old)] if S.intersection(es) else [ch(a,m,tuple(old)),top(a,m,old)]
            ss=vector(F,[x*y for x in ss for y in vals])
        Um=F(-1)**(m+1)*fac(2*m+2)/fac(m+1)**2
        return ss*scale(m)*Um**len(S)*prod((h(m,ks[k]) for k in range(3) if k not in S),start=F(1))
    def point(m,ks):
        return scale(m)*prod((h(m,k) for k in ks),start=F(1))*prod((ch(a,m,tuple(ks[k] for k in es)) for a,es in zip(alphas,edges)),start=F(1))
    def free_rows(E):
        I=matrix.identity(E.base_ring(),E.ncols()); rows=[]
        for j in range(E.ncols()):
            hits=[i for i in range(E.nrows()) if E.row(i)==I.row(j)]
            if not hits: raise ArithmeticError('born source embedding lacks a retained actual coordinate')
            rows.append(hits[0])
        if len(set(rows))!=len(rows): raise ArithmeticError('born retained coordinate is ambiguous')
        return rows
    subsets=[(1,),(2,),(1,2)] if args.subset=='all' else [tuple(int(c)-1 for c in args.subset)]
    artifacts=[]; reports=[]
    for S0 in subsets:
        S=set(S0); stratum=next(r for r in source['strata'] if set(r['born_axes'])==S)
        oldaxes=[i for i in [1,2] if i not in S]; forced2=1 in S; taildim=2 if S=={1} else 1
        indices=[2,3,4,8,9,10,11,12] if forced2 else list(range(13)); columns=[1,3] if forced2 else list(range(4)); incidentdim=len(columns)
        local_reports=[]; target_rows=[]
        for vals in product(range(n+1),repeat=len(oldaxes)):
            ks=[0,0,0]
            for k,a in zip(oldaxes,vals): ks[k]=a
            oldx={0:L(X),1:L(v**(2*ks[1])),2:L(v**(2*ks[2]))}
            @lru_cache(None)
            def tail(a,es,born,d,ts):
                born=set(born); ts=dict(ts); ans=L(0)
                for s in range(max(ts[k] for k in es if k in born),d+1):
                    z=L(F(-1)**(a*(s-1))*v**(a*(s*s+s-2))*N**(2*a*(s-1))*qi(2*n+2*s+1)/qi(2*n+3))
                    for k in es:
                        if k in born:
                            z*=prod((qi(2*n+i) for i in range(3,s+ts[k]+1)),start=F(1))/fac(s-ts[k])
                        else:
                            for i in range(2,s+1): z*=ratio(i,oldx[k])
                    ans+=z
                return ans
            def bounded_row(born,d,ts):
                born=set(born); outside=L(v**(-4*n*d-2*d*d-4*d)*qi(n+1)/qi(n+d+1))
                for k in range(3):
                    if k in born:
                        t=ts[k];outside*=F(-1)**(t-1)*fac(d-t)
                        outside/=prod((qi(n+i)**2 for i in range(2,t+1)),start=F(1))
                        outside/=prod((qi(2*n+i) for i in range(3,d+t+2)),start=F(1))
                    else:
                        for i in range(1,d+1):
                            outside*=v*L(v**(2*i)*N**2-oldx[k])/(v**(2*i+2)*N**2*oldx[k]-1)
                row=vector(L,[1])
                for a,es in zip(alphas,edges):
                    if born.intersection(es):
                        outside*=tail(a,es,tuple(sorted(born)),d,tuple(sorted(ts.items())))
                        piece=vector(L,[1])
                    else: piece=unforced_prefix(a,es,d,oldx)
                    row=vector(L,[x*y for x in row for y in piece])
                return outside*row
            forcing=vector(L,incidentdim*taildim); child=vector(F,taildim)
            for d in range(1,14):
                for tvals in product(range(1,d+1),repeat=len(S)):
                    ts=dict(zip(sorted(S),tvals));forcing+=L(weights[d])*bounded_row(S,d,ts)
                childborn=S|{0}
                for tvals in product(range(1,d+1),repeat=len(childborn)):
                    ts=dict(zip(sorted(childborn),tvals)); row=bounded_row(childborn,d,ts)
                    for j,f in enumerate(row):
                        if f.numerator().degree()>0 or f.denominator().degree()>0:
                            raise ArithmeticError('new-k1 child coefficient retains unborn k1')
                        child[j]+=weights[d]*at(f,F(1))
            k2=0 if forced2 else ks[1]
            M=q['incident_connection'].matrix_from_rows_and_columns(columns,columns).apply_map(lambda f:first_embed(f,k2)).change_ring(L)
            B=q['incident_basis'].matrix_from_rows_and_columns(indices,columns).apply_map(lambda f:first_embed(f,k2)).change_ring(L)
            coeff=vector(F,len(indices)*taildim);flux=matrix(L,taildim,incidentdim)
            for t in range(taildim):
                original=vector(L,[forcing[i*taildim+t] for i in range(incidentdim)]); local=[]
                for i in range(incidentdim):
                    f=original[i]-sum((shift(flux[t,j])*M[j,i] for j in range(i)),L(0))
                    if forced2 and i==0 or not forced2 and i==1: rec=reduce_top_axis(f,M[i,i],v,N,14)
                    elif not forced2 and i==0:rec=reduce_first_axis(f,M[i,i],v,N,L(v**(2*k2)),14)
                    else:rec=reduce_upper(f,M[i,i],v,N,L(v**(2*k2)),14,keep_self=True,retain_linear=forced2 or i==3,double_zero=forced2 or i==3)
                    flux[t,i]=rec['flux'];local+=list(rec['remainder'])
                restored=vector(L,local)*B
                if original!=flux.row(t).apply_map(shift)*M-flux.row(t)+restored:
                    raise ArithmeticError('actual bounded shell original first-source rational replay fails')
                for j,c in enumerate(local):coeff[j*taildim+t]=F(c)
            # The lower primitive coordinates are the actual first-axis trace.
            Epos=matrix(F,[[-1/v/(v-1/v),v/(v-1/v)],[0,v**4*N**2*qi(2*n+3)]])
            if forced2:Elow=Epos
            else:
                neg=-v**(-2)/(N*v**ks[1])*qi(2*n+3)/qi(n+1-ks[1])
                Elow=Epos.tensor_product(matrix(F,[[1],[neg]]))
            lowerrow=vector(F,2*taildim)
            for t in range(taildim):
                rr=vector(F,[at(f,1) for f in flux.row(t)])*Elow
                for j,c in enumerate(rr):lowerrow[j*taildim+t]=-c
            # Actual k1=n incident source is a single-term channel. Contract
            # the canonical cancelled transport with its exact child ratio.
            pos=[ch(2,n,(n,)),top(2,n,[n])]
            childpos=top(2,n,[])
            if forced2:negvals=[top(-1,n,[n])]; childneg=top(-1,n,[])
            else:negvals=[ch(-1,n,(n,ks[1])),top(-1,n,[n,ks[1]])];childneg=top(-1,n,[ks[1]])
            endpoint=vector(F,[a*b/(childpos*childneg)*h(n,n)/U for a in pos for b in negvals])
            upper=vector(F,taildim)
            for t in range(taildim):
                canonical=flux.row(t).apply_map(shift)*M
                upper[t]=vector(F,[at(f,N**2) for f in canonical]).dot_product(endpoint)
            affine=vector(F,list(coeff)+list(lowerrow)+list(child+upper))
            E=stratum['elimination_embedding']; retained=free_rows(E)
            reduced=affine*E.apply_map(lambda f:ev_network(f,ks)).change_ring(F)
            reachable=stratum['readout_reachable_indices']; outside=[i for i in range(len(reduced)) if i not in reachable and reduced[i]]
            actual=next(r['state'] for r in stratum['actual_source_states'] if r['n']==n and r['indices']==ks)
            if affine.dot_product(actual)!=reduced.dot_product(vector(F,[actual[i] for i in retained])):
                raise ArithmeticError('actual primitive target embedding mismatch')
            direct=F(0);oldbox=F(0);childbox=F(0)
            for d in range(1,14):
                for tvals in product(range(1,d+1),repeat=len(S)):
                    new=list(ks)
                    for k,t in zip(sorted(S),tvals):new[k]=n+t
                    for k1 in range(n+d+1):
                        new[0]=k1; value=weights[d]*point(n+d,new);direct+=value
                        if k1<=n:oldbox+=value
                        else:childbox+=value
            predicted=affine.dot_product(actual)
            if predicted!=direct:raise ArithmeticError(('actual integrated born target row mismatch',S0,ks,predicted,direct))
            rec=dict(born_axes=list(S0),remaining_indices=ks,readout_module_dimension=len(reachable),
                     target_uses_readout_module=not outside,outside_readout_coordinates=outside,
                     actual_target=int(direct),actual_old_k1_box=int(oldbox),actual_new_k1_child_box=int(childbox),
                     terminal_first_coefficients=list(map(int,upper)),
                     actual_first_source_rational_replay=True,actual_full_k1_shell_target_replay=True)
            local_reports.append(rec); target_rows.append(dict(indices=ks,first_forcing=forcing,
                first_flux=flux,full_affine_target=affine,reduced_target=reduced,
                readout_target=vector(F,[reduced[i] for i in reachable]),actual_source=actual,
                retained_indices=retained,report=rec))
            print(json.dumps(rec),flush=True)
        total=sum((F(r['actual_target']) for r in local_reports),F(0))
        old=next(r for r in ledger['report']['actual_created_strata'] if set(r['born_axes'])==S)
        if total!=F(old['raw_target']):raise ArithmeticError('actual birth target stratum sum mismatch')
        report=dict(born_axes=list(S0),readout_module_dimension=stratum['report']['readout_invariant_states'],
                    actual_lattice_points=len(local_reports),raw_target=int(total),
                    all_actual_target_rows_use_readout_module=all(r['target_uses_readout_module'] for r in local_reports))
        reports.append(report);artifacts.append(dict(born_axes=S0,target_rows=target_rows,report=report))
    report=dict(status='actual_bounded_birth_targets_in_integrated_source_modules_replayed',n=n,
                prime=int(F.characteristic()),v=int(v),strata=reports,source_independence_not_assumed=True,
                old_first_box_negative_lower_and_terminal_flux_retained=True,
                actual_new_first_child_shell_retained=True,different_birth_domains_not_padded=True,
                characteristic_zero=False,kernel_source_binding_complete=False,ann_all_proved=False,
                seconds=time.perf_counter()-start)
    stem='actual_integrated_birth_target_lattice_n'+str(n)+('_'+args.subset if args.subset!='all' else '')
    save(dict(strata=artifacts,report=report),str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
