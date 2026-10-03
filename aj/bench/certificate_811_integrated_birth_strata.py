"""Integrate k1 in each actual born stratum not already born in k1.

Reuses the verified firstincident13 local laws, specializes a forced negative
vertex only through its actual top formula, and retains lower/created traces.
Source guards and actual remaining-index domains are never erased.
"""
import json,sys,time
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_network import evaluator

def main():
    start=time.perf_counter();q=load(str(OUT/'fullincident_boundary13_quotient_formal.sobj'));net=load(str(OUT/'network_flat_state.sobj'));pr=load(str(OUT/'actual_integrated_affine56_constraint_primitive.sobj'));bm=load(str(OUT/'actual_boundary_source_modules.sobj'));modules=bm['birth_modules'];K=net['field'];v,N,*Vs=map(K,K.ring().gens());L=q['incident_basis'].base_ring();X=L.ring().gen();K0=q['field'];qi=lambda x:(x-1/x)/(v-1/v);edges=[(0,),(0,1),(1,2),(2,)];alphas=[2,-1,2,-3];local=net['vertex_transports'];I2=matrix.identity(K,2);reports=[];artifacts=[]
    def tensor(xs):
        out=xs[0]
        for x in xs[1:]:out=out.tensor_product(x)
        return out
    def coeff(f,forced2):
        xs=[v,N,K(1) if forced2 else Vs[1]**2,Vs[2]**2]
        return K(f.numerator()(*xs))/f.denominator()(*xs)
    def full(f,forced2):
        def pol(p):return sum((coeff(K0(c),forced2)*Vs[0]**(2*i) for i,c in enumerate(p.list())),K(0))
        return pol(f.numerator())/pol(f.denominator())
    def at0(f):return K(f.numerator()(v,N,K(1),Vs[1],Vs[2]))/f.denominator()(v,N,K(1),Vs[1],Vs[2])
    def shift(f,d):
        xs=[v,v*N if d==3 else N]+[Vi*v if d==i else Vi for i,Vi in enumerate(Vs)]
        return K(f.numerator()(*xs))/f.denominator()(*xs)
    def newbasis(f):
        xs=[v,v*N,v*N,Vs[1],Vs[2]]
        return K(f.numerator()(*xs))/f.denominator()(*xs)
    def topcolor(a,old):
        out=K(-1)**a*v**(4*a)*N**(2*a)*qi(v**5*N**2)/qi(v**3*N**2)
        for i in old:out*=qi(v**2*N*Vs[i])/qi(v**2*N/Vs[i])
        return out
    def topindex(i):return qi(v**2*N*Vs[i])*qi(v*N/Vs[i])
    Ucolor=-qi(v**3*N**2)*qi(v**4*N**2)/qi(v**2*N)**2;scaleColor=N**(-4)*v**(-6)*qi(v*N)/qi(v**2*N)
    F=GF(1000003);fv=F(4);actual,ch,_=evaluator(fv,include_channels=True)
    @lru_cache(None)
    def qint(m):return (fv**m-fv**(-m))/(fv-fv**(-1))
    @lru_cache(None)
    def fac(m):return prod((qint(j) for j in range(1,m+1)),start=F(1))
    def h(n,k):return F(-1)**k*fac(n-k)/(fac(k)**2*fac(n+k+1))
    def scale(n):return fv**(-2*n*(n+2))/qint(n+1)
    def top0(a,n,ks):return F(-1)**(a*(n+1))*fv**(a*(n+1)*(n+2))*qint(2*n+3)*prod((fac(n+1+k)/fac(n+1-k) for k in ks),start=F(1))
    def atom(S,n,ks):
        out=vector(F,[1]);U=F(-1)**(n+1)*fac(2*n+2)/fac(n+1)**2
        for a,es in zip(alphas,edges):
            old=[ks[k] for k in es if k not in S];vals=[top0(a,n,old)] if S.intersection(es) else [ch(a,n,tuple(old)),top0(a,n,old)];out=vector(F,[x*y for x in out for y in vals])
        return out*scale(n)*U**len(S)*prod((h(n,ks[k]) for k in range(3) if k not in S),start=F(1))
    def ev(f,n,ks):
        xs=[fv,fv**n]+[fv**k for k in ks];den=f.denominator().change_ring(F)(*xs)
        if not den:raise ArithmeticError('actual integrated born-stratum denominator guard failed')
        return F(f.numerator().change_ring(F)(*xs))/den
    for S0 in [(1,),(2,),(1,2)]:
        S=set(S0);forced2=1 in S;remaining=[i for i in [1,2] if i not in S];indices=[2,3,4,8,9,10,11,12] if forced2 else list(range(13));columns=[1,3] if forced2 else list(range(4));incdim=2 if forced2 else 4;taildims=[1 if S.intersection(es) else 2 for es in edges[2:]];taildim=prod(taildims);nv=len(indices)*taildim;nl=2*taildim;nb=taildim;total=nv+nl+nb
        incbasis=q['incident_basis'].matrix_from_rows_and_columns(indices,columns).apply_map(lambda f:full(f,forced2)).change_ring(K);B=incbasis.tensor_product(matrix.identity(K,taildim))
        # Local flux arrays have firstphysical4 coordinates, which can be read
        # directly from the immutable local records before any tensor products.
        localflux={d:matrix(L,[rec['flux'] for rec in q['local_records'] if rec['direction']==d]).matrix_from_rows_and_columns(indices,columns).apply_map(lambda f:full(f,forced2)).change_ring(K) for d in [1,3]}
        localT={d:q['firstincident_matrices'][i].matrix_from_rows_and_columns(indices,indices).apply_map(lambda f:coeff(f,forced2)).change_ring(K) for i,d in enumerate([1,3])};sourceMatrices={};outside={};tailMatrices={}
        for d in remaining+[3]:
            factors=[]
            for a,es,vertex in zip(alphas[2:],edges[2:],local[2:]):
                old=[k for k in es if k not in S]
                if S.intersection(es):ratio=topcolor(a,old) if d==3 else topindex(d) if d in old else K(1);factors.append(matrix(K,1,1,[ratio]))
                else:factors.append(vertex[-1] if d==3 else vertex[es.index(d)] if d in es else I2)
            tail=tensor(factors);tailMatrices[d]=tail
            if d==3:
                gauge=scaleColor*Ucolor**len(S)*v
                for i in remaining:gauge*=qi(v*N/Vs[i])/qi(v**2*N*Vs[i])
                T=localT[3].tensor_product(tail)*gauge;Frow=localflux[3].tensor_product(tail)*gauge
            elif d==1:T=localT[1].tensor_product(tail);Frow=localflux[1].tensor_product(tail)
            else:T=matrix.identity(K,len(indices)).tensor_product(tail)*net['scalar_index_ratios'][2];Frow=matrix(K,nv,incdim*taildim)
            outside[d]=gauge if d==3 else K(1);sourceMatrices[d]=(T,Frow)
        Epos=matrix(K,[[-1/v/(v-1/v),v/(v-1/v)],[0,v**4*N**2*qi(v**3*N**2)]]);negRatio=-v**(-2)/(N*Vs[1])*qi(v**3*N**2)/qi(v*N/Vs[1]);Eneg=matrix(K,[[1],[negRatio]]) if not forced2 else matrix.identity(K,1);Elower=Epos.tensor_product(Eneg).tensor_product(matrix.identity(K,taildim));lowerMatrices={}
        for d in remaining+[3]:
            positive=matrix.diagonal(K,[1,v**6*N**4]) if d==3 else I2
            if forced2:negative=topcolor(-1,[]) if d==3 else K(1)
            else:negative=-v**(-3)*N**(-2)*qi(v**2*N*Vs[1])/qi(v*N/Vs[1]) if d==3 else v*qi(v**2*N*Vs[1])*qi(N/Vs[1]) if d==1 else K(1)
            if d==3:
                gauge=scaleColor*Ucolor**len(S)*qi(v*N)/qi(v**2*N)
                for i in remaining:gauge*=qi(v*N/Vs[i])/qi(v**2*N*Vs[i])
            else:gauge=net['scalar_index_ratios'][d]
            lowerMatrices[d]=positive.tensor_product(tailMatrices[d])*negative*gauge
        child=next(m for m in modules if set(m['born_axes'])==S|{0});childMatrices=child['transports'];col0=matrix(K,[[1],[v**8*N**4*qi(v**5*N**2)]]);nt=-v**(-4)*N**(-2)*qi(v**5*N**2)
        if not forced2:nt*=qi(v**2*N*Vs[1])/qi(v**2*N/Vs[1])
        col1=matrix(K,1,1,[nt]) if forced2 else matrix(K,[[1],[nt]]);creationGauge=scaleColor*Ucolor**len(S)/qi(v**3*N**2)
        for i in remaining:creationGauge*=qi(v*N/Vs[i])/qi(v**2*N*Vs[i])
        creationPhysical=col0.tensor_product(col1).tensor_product(tailMatrices[3])*creationGauge;creation=B.apply_map(newbasis)*creationPhysical;A={}
        for d,(T,Flux) in sourceMatrices.items():
            M=matrix(K,total,total);M[:nv,:nv]=T;M[:nv,nv:nv+nl]=-Flux.apply_map(at0)*Elower
            if d==3:M[:nv,nv+nl:]=creation
            M[nv:nv+nl,nv:nv+nl]=lowerMatrices[d];M[nv+nl:,nv+nl:]=childMatrices[d];A[d]=M
        c=pr['primitive_coefficient'];b1=coeff(c,False)*(1-v**2*N**2);Rlower=v**4*N**2*qi(v**3*N**2)*(K(1) if forced2 else negRatio);gLower=b1*Rlower;gBirth=coeff(pr['birth_coefficient'],False);constraint=load(str(OUT/'actual_integrated_affine56_constraint.sobj'));oldG=constraint['generator'];gConst=coeff(oldG[0,28],False);gSelf=coeff(oldG[0,36],False);elim=[indices.index(12)*taildim+t for t in range(taildim)];keep=[j for j in range(total) if j not in elim];G=matrix(K,taildim,total)
        for t in range(taildim):G[t,indices.index(8)*taildim+t]=gConst;G[t,indices.index(11)*taildim+t]=gSelf;G[t,elim[t]]=1;G[t,nv+taildim+t]=gLower;G[t,nv+nl+t]=gBirth
        E=matrix(K,total,len(keep))
        for j,k in enumerate(keep):E[k,j]=1
        for j,k in enumerate(elim):E[k,:]=-G.matrix_from_columns(keep).row(j)
        if any((G*E).list()):raise ArithmeticError('integrated birth source primitive elimination failed')
        reduced={}
        for d,M in A.items():
            T=(M*E).matrix_from_rows(keep)
            if M*E!=E.apply_map(lambda f:shift(f,d))*T:raise ArithmeticError(('born-stratum actual primitive not transport-stable',S0,d))
            reduced[d]=T
        reachable={keep.index(0)}
        while True:
            expanded=reachable|{j for i in reachable for M in reduced.values() for j in range(len(keep)) if M[i,j]}
            if expanded==reachable:break
            reachable=expanded
        reachable=sorted(reachable);reducedReach={d:M.matrix_from_rows_and_columns(reachable,reachable) for d,M in reduced.items()};states=[];checks=0;constraintChecks=0
        def sourceState(n,ks):
            volume=vector(F,nv)
            for k1 in range(n+1):
                oldks=list(ks);oldks[0]=k1;volume+=B.apply_map(lambda f:ev(f,n,oldks)).change_ring(F)*atom(S,n,oldks)
            low=vector(F,[1,fv**(2*n*n+4*n)]);ks0=list(ks);ks0[0]=0
            if forced2:low*=top0(-1,n,[])
            else:low*=F(-1)**n*fv**(-n*n-2*n+ks[1])*fac(n+ks[1]+1)/fac(n-ks[1])
            for a,es in zip(alphas[2:],edges[2:]):
                old=[ks[k] for k in es if k not in S];vals=[top0(a,n,old)] if S.intersection(es) else [ch(a,n,tuple(old)),top0(a,n,old)];low=vector(F,[x*y for x in low for y in vals])
            U=F(-1)**(n+1)*fac(2*n+2)/fac(n+1)**2;low*=scale(n)*U**len(S)*h(n,0)*prod((h(n,ks[k]) for k in remaining),start=F(1));return vector(F,list(volume)+list(low)+list(atom(S|{0},n,ks)))
        for n in range(4):
            for vals in product(range(n+1),repeat=len(remaining)):
                ks=[0,0,0]
                for k,val in zip(remaining,vals):ks[k]=val
                ss=sourceState(n,ks);states.append(dict(n=n,indices=ks,state=ss))
                if any(G.apply_map(lambda f:ev(f,n,ks)).change_ring(F)*ss):raise ArithmeticError('actual born-integrated primitive relation source mismatch')
                constraintChecks+=1
                for d,M in A.items():
                    if d<3 and ks[d]>=n:continue
                    new=list(ks);newn=n
                    if d==3:newn+=1
                    else:new[d]+=1
                    if M.apply_map(lambda f:ev(f,n,ks)).change_ring(F)*ss!=sourceState(newn,new):raise ArithmeticError(('actual born-integrated affine source mismatch',S0,n,ks,d))
                    checks+=1
        rec=dict(born_axes=list(S0),remaining_axes=remaining,physical_first_basis_states=nv,lower_trace_states=nl,created_first_states=nb,affine_states=total,primitive_relations=taildim,reduced_states=len(keep),readout_invariant_states=len(reachable),exact_primitive_transport_stability=True,actual_source_affine_checks=checks,actual_primitive_checks_including_faces=constraintChecks,characteristic_zero_coefficient_construction=True,actual_source_checks_finite_field_only=True,kernel_source_binding_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start);reports.append(rec);artifacts.append(dict(born_axes=S0,remaining_axes=remaining,first_basis=B,full_affine_transports=A,primitive_generator=G,elimination_embedding=E,reduced_transports=reduced,readout_reachable_indices=reachable,readout_transports=reducedReach,actual_source_states=states,source_definition='finite k1 sum of actual birth baseline; lower primitive source; first-created child baseline',report=rec));save(dict(field=K,strata=artifacts,partial=len(artifacts)<3),str(OUT/'actual_integrated_birth_strata.sobj'));print(json.dumps(rec),flush=True)
    report=dict(status='actual_first_integrated_birth_strata_replayed',strata=reports,actual_child_domains_retained=True,source_state_independence_not_assumed=True,second_created_source_binding_kernel_complete=False,fixed_raw_target_next_stage_open=True,ann_all_proved=False,seconds=time.perf_counter()-start);(OUT/'actual_integrated_birth_strata.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
