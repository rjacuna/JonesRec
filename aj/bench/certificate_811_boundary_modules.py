"""Exact lower-slice and bounded birth-state modules for actual 8_11 source.

No annihilation premise. Seven born-axis subsets yield small source atoms;
all coefficient matrices retain original guards. Source replay is finite-field
diagnostic; characteristic-zero rational transport algebra is saved separately.
"""
import json,sys,time
from functools import lru_cache
from itertools import combinations,product
from math import prod
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_network import evaluator

def main():
    start=time.perf_counter();net=load(str(OUT/'network_flat_state.sobj'));K=net['field'];v,N,*Vs=map(K,K.ring().gens());qi=lambda x:(x-1/x)/(v-1/v);incidents=[(0,),(0,1),(1,2),(2,)];alphas=[2,-1,2,-3];locals=net['vertex_transports'];I2=matrix.identity(K,2)
    def tensor(xs):
        ans=xs[0]
        for a in xs[1:]:ans=ans.tensor_product(a)
        return ans
    def scalar(a):return matrix(K,1,1,[a])
    def restrict(f):
        xs=[v,N,K(1),Vs[1],Vs[2]]
        return K(f.numerator()(*xs))/f.denominator()(*xs)
    Epos=matrix(K,[[-1/v/(v-1/v),v/(v-1/v)],[0,v**4*N**2*qi(v**3*N**2)]]);negative_top_ratio=-v**(-2)/(N*Vs[1])*qi(v**3*N**2)/qi(v*N/Vs[1]);Eneg=matrix(K,[[1],[negative_top_ratio]]);E=Epos.tensor_product(Eneg).tensor_product(matrix.identity(K,4));lower={}
    J=Vs[0];V=Vs[1];negative_primitive_identity=V/J*qi(v*J*V)+v*J*V*qi(J/V)-qi(v*J**2)
    if negative_primitive_identity:raise ArithmeticError('negative leaf primitive qinteger identity fails')
    for direction in [1,2,3]:
        mats=[matrix.identity(K,2) if direction<3 else matrix.diagonal(K,[1,v**6*N**4])]
        for j in range(1,4):
            if j==1:
                ratio=-v**(-3)*N**(-2)*qi(v**2*N*Vs[1])/qi(v*N/Vs[1]) if direction==3 else v*qi(v**2*N*Vs[1])*qi(N/Vs[1]) if direction==1 else K(1)
                mats.append(matrix(K,1,1,[ratio]))
            else:mats.append(locals[j][-1].apply_map(restrict) if direction==3 else locals[j][incidents[j].index(direction)].apply_map(restrict) if direction in incidents[j] else I2)
        gauge=net['scalar_color_ratio'] if direction==3 else net['scalar_index_ratios'][direction]
        B=tensor(mats)*restrict(gauge);M=net['transports'][direction].apply_map(restrict)*restrict(gauge)
        xs=[v,v*N,K(1),Vs[1],Vs[2]] if direction==3 else [v,N,K(1),Vs[1]*v if direction==1 else Vs[1],Vs[2]*v if direction==2 else Vs[2]]
        shiftedE=E.apply_map(lambda f:K(f.numerator()(*xs))/f.denominator()(*xs))
        if M*E!=shiftedE*B:raise ArithmeticError('actual lower positive-leaf embedding transport fails')
        lower[direction]=B
    modules=[]
    for size in range(1,4):
        for subset in combinations(range(3),size):
            S=set(subset);remaining=[k for k in range(3) if k not in S];forced=[bool(S.intersection(ks)) for ks in incidents];dims=[1 if b else 2 for b in forced];directions={}
            for direction in remaining+[3]:
                factors=[]
                for a,ks,isforced,vertex in zip(alphas,incidents,forced,locals):
                    old=[k for k in ks if k not in S]
                    if isforced:
                        if direction==3:
                            r=K(-1)**a*v**(4*a)*N**(2*a)*qi(v**5*N**2)/qi(v**3*N**2)
                            for k in old:r*=qi(v**2*N*Vs[k])/qi(v**2*N/Vs[k])
                        elif direction in old:r=qi(v**2*N*Vs[direction])*qi(v*N/Vs[direction])
                        else:r=K(1)
                        factors.append(scalar(r))
                    else:factors.append(vertex[-1] if direction==3 else vertex[ks.index(direction)] if direction in ks else I2)
                if direction==3:
                    gauge=N**(-4)*v**(-6)*qi(v*N)/qi(v**2*N)
                    gauge*=(-qi(v**3*N**2)*qi(v**4*N**2)/qi(v**2*N)**2)**size
                    for k in remaining:gauge*=qi(v*N/Vs[k])/qi(v**2*N*Vs[k])
                else:gauge=net['scalar_index_ratios'][direction]
                directions[direction]=tensor(factors)*gauge
            modules.append(dict(born_axes=list(subset),unborn_axes=remaining,vertex_forced_top=forced,dimension=prod(dims),transports=directions,baseline_U_color_ratio=-qi(v**3*N**2)*qi(v**4*N**2)/qi(v**2*N)**2))
    # Independent actual finite source replay, with every operator denominator
    # checked before evaluation. Never interpret total division at a pole.
    F=GF(1000003);fv=F(4);actual,Z,top=evaluator(fv,include_channels=True);fqi=lambda m:(fv**m-fv**(-m))/(fv-fv**(-1))
    @lru_cache(None)
    def fac(m):return prod((fqi(j) for j in range(1,m+1)),start=F(1))
    def h(n,k):return F(-1)**k*fac(n-k)/(fac(k)**2*fac(n+k+1))
    def scale(n):return fv**(-2*n*(n+2))/fqi(n+1)
    def top0(a,n,old):
        j=n+1
        return F(-1)**(a*j)*fv**(a*j*(j+1))*fqi(2*j+1)*prod((fac(j+k)/fac(j-k) for k in old),start=F(1))
    def atom(module,n,ks):
        S=set(module['born_axes']);U=F(-1)**(n+1)*fac(2*n+2)/fac(n+1)**2;out=vector(F,[1])
        for a,edges,forced in zip(alphas,incidents,module['vertex_forced_top']):
            old=[ks[k] for k in edges if k not in S];values=[top0(a,n,old)] if forced else [Z(a,n,tuple(old)),top0(a,n,old)]
            out=vector(F,[x*y for x in out for y in values])
        return out*scale(n)*U**len(S)*prod((h(n,ks[k]) for k in module['unborn_axes']),start=F(1))
    def evaluate(f,n,ks):
        xs=[fv,fv**n]+[fv**k for k in ks];den=f.denominator().change_ring(F)(*xs)
        if not den:raise ArithmeticError('boundary module denominator guard failed')
        return F(f.numerator().change_ring(F)(*xs))/den
    def bounded_tail(a,edges,S,n,ks,ts,d):
        start=max(ts[k] for k in edges if k in S);ans=F(0);N=fv**n
        for s in range(start,d+1):
            r=F(-1)**(a*(s-1))*fv**(a*(s*s+s-2))*N**(2*a*(s-1))*fqi(2*n+2*s+1)/fqi(2*n+3)
            for k in edges:
                if k in S:r*=prod((fqi(2*n+i) for i in range(3,s+ts[k]+1)),start=F(1))/fac(s-ts[k])
                else:r*=prod((fqi(n+i+ks[k])/fqi(n+i-ks[k]) for i in range(2,s+1)),start=F(1))
            ans+=r
        return ans
    checks=0;birthchecks=0;lowerchecks=0;module_reports=[]
    for module in modules:
        S=set(module['born_axes']);old=module['unborn_axes'];localchecks=0
        for n in range(4):
            for vals in product(range(n+1),repeat=len(old)):
                ks=[0,0,0]
                for k,value in zip(old,vals):ks[k]=value
                ss=atom(module,n,ks)
                for direction,M in module['transports'].items():
                    if direction<3 and ks[direction]>=n:continue
                    new=list(ks);newn=n
                    if direction==3:newn+=1
                    else:new[direction]+=1
                    if M.apply_map(lambda f:evaluate(f,n,ks)).change_ring(F)*ss!=atom(module,newn,new):raise ArithmeticError('actual birth atom transport mismatch')
                    checks+=1;localchecks+=1
                if n not in [1,2]:continue
                for d in [1,2,5,13]:
                    for valsborn in product(sorted({1,d}),repeat=len(S)):
                        ts=dict(zip(sorted(S),valsborn));newks=[n+ts[k] if k in S else ks[k] for k in range(3)];factor=fv**(-4*n*d-2*d*d-4*d)*fqi(n+1)/fqi(n+d+1)
                        for k in old:factor*=prod((fqi(n+i-ks[k])/fqi(n+i+ks[k]+1) for i in range(1,d+1)),start=F(1))
                        for k in S:factor*=F(-1)**(ts[k]-1)*fac(d-ts[k])/prod((fqi(n+i)**2 for i in range(2,ts[k]+1)),start=F(1))/prod((fqi(2*n+i) for i in range(3,d+ts[k]+2)),start=F(1))
                        readout=matrix.identity(F,module['dimension'])
                        for offset in range(d):
                            factors=[]
                            for forced,vertex in zip(module['vertex_forced_top'],locals):factors.append(matrix.identity(F,1) if forced else vertex[-1].apply_map(lambda f:evaluate(f,n+offset,ks)).change_ring(F))
                            readout=tensor(factors)*readout
                        for a,edges,forced in zip(alphas,incidents,module['vertex_forced_top']):
                            if forced:factor*=bounded_tail(a,edges,S,n,ks,ts,d)
                        expected=factor*(readout*ss)[0];actualvalue=scale(n+d)*prod((h(n+d,k) for k in newks),start=F(1))*prod((Z(a,n+d,tuple(newks[k] for k in edges)) for a,edges in zip(alphas,incidents)),start=F(1))
                        if expected!=actualvalue:raise ArithmeticError(('actual bounded birth source mismatch',sorted(S),n,ks,ts,d,expected,actualvalue))
                        birthchecks+=1
        module_reports.append(dict(born_axes=module['born_axes'],dimension=module['dimension'],actual_transport_checks=localchecks))
    for n in range(5):
        for k2,k3 in product(range(n+1),repeat=2):
            ks=[0,k2,k3];ss=vector(F,[1,fv**(2*n*n+4*n)])
            negative_closed=F(-1)**n*fv**(-n*n-2*n+k2)*fac(n+k2+1)/fac(n-k2)
            if negative_closed!=Z(-1,n,(0,k2)):raise ArithmeticError('negative leaf closed source formula mismatch')
            ss*=negative_closed
            for a,edges in zip(alphas[2:],incidents[2:]):ss=vector(F,[x*y for x in ss for y in [Z(a,n,tuple(ks[k] for k in edges)),top0(a,n,[ks[k] for k in edges])]])
            ss*=scale(n)*h(n,0)*h(n,k2)*h(n,k3);physical=vector(F,[1])
            for a,edges in zip(alphas,incidents):physical=vector(F,[x*y for x in physical for y in [Z(a,n,tuple(ks[k] for k in edges)),top0(a,n,[ks[k] for k in edges])]])
            physical*=scale(n)*h(n,0)*h(n,k2)*h(n,k3)
            if E.apply_map(lambda f:evaluate(f,n,ks)).change_ring(F)*ss!=physical:raise ArithmeticError('actual lower-source Gaussian embedding mismatch')
            lowerchecks+=1
    def pol(p):return [{'exponents':list(map(int,e)),'coefficient':str(c)} for e,c in p.dict().items()]
    def frac(f):return dict(numerator=pol(f.numerator()),denominator=pol(f.denominator()))
    def mat(M):return dict(rows=M.nrows(),columns=M.ncols(),entries=[[frac(f) for f in row] for row in M.rows()])
    definitions=dict(negativeLeafPrimitive='U_j=(-1)^j*v^(-j^2-2j+k)*qfac(j+k+1)*rfac(j-k); U_j-U_(j-1)=summand_j',negativeLeafClosed='Z_-1(n,k)=(-1)^n*v^(-n^2-2n+k)*qfac(n+k+1)*rfac(n-k)',negativePrimitiveLocalIdentity='v^(-j+k)*qn(j+k+1)+v^(j+k+1)*qn(j-k)=qn(2j+1)',U='(-1)^(n+1)*qfac(2n+2)/qfac(n+1)^2',lowerGaussian='T(n)=v^(2n^2+4n)',birthBaseline='scale(n)*U(n)^card(S)*product_unborn H(n,ki)*tensor(vertices: forced top(alpha,n,unborn incident indices); otherwise [Z(alpha,n,incident indices),top])',bornWeightRatio='(-1)^(t-1)*qfac(d-t)/(product_i=2..t qn(n+i)^2 * product_i=3..d+t+1 qn(2n+i))',bornChannelRatio='sum_s=max_born(t)..d (-1)^(alpha*(s-1))*v^(alpha*(s^2+s-2))*N^(2*alpha*(s-1))*qn(2n+2s+1)/qn(2n+3) * product_born(product_i=3..s+t qn(2n+i)/qfac(s-t)) * product_unborn(product_i=2..s qn(n+i+ki)/qn(n+i-ki))',indexTransportScope='all unborn indices <= n and shifted index < n',colorTransportScope='all unborn indices <= n',originalDenominatorGuards='every serialized original denominator is nonzero before any evaluation; no total division at faces')
    report=dict(status='actual_boundary_source_modules_replayed',birth_modules=module_reports,actual_birth_atom_transport_checks=checks,actual_bounded_birth_source_checks=birthchecks,actual_lower_source_embedding_checks=lowerchecks,lower_embedding_transport_equalities_characteristic_zero=True,lower_state_dimension=8,source_premise_annihilation_used=False,finite_source_checks_characteristic_zero=False,kernel_source_binding_complete=False,aggregate_boundary_target_solved=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(lower_embedding=E,negative_primitive_identity=negative_primitive_identity,lower_transports=lower,birth_modules=modules,definitions=definitions,report=report),str(OUT/'actual_boundary_source_modules.sobj'));portable=dict(schema='actual.boundary.source.modules.v1',variables=list(map(str,K.ring().gens())),definitions=definitions,lower_embedding=mat(E),lower_transports={str(k):mat(M) for k,M in lower.items()},birth_modules=[dict(born_axes=m['born_axes'],unborn_axes=m['unborn_axes'],vertex_forced_top=m['vertex_forced_top'],dimension=m['dimension'],transports={str(k):mat(M) for k,M in m['transports'].items()}) for m in modules],report=report);(OUT/'actual_boundary_source_modules.json').write_text(json.dumps(portable,separators=(',',':'))+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
