"""Actual integrated first-quotient plus lower/born affine source module.

z44 is a genuine finite k1 sum. lower8 and birth{1}4 share its remaining
k2/k3 box; all other birth strata retain their own lower-dimensional domains.
This construction preserves endpoint corrections and does not assume AnnAll.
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
    start=time.perf_counter();first=load(str(OUT/'fullincident_boundary13_quotient_formal.sobj'));geometry=json.loads((OUT/'fullincident_boundary13_geometry.json').read_text());keep=geometry['actual_readout_reachable_indices'];boundary=load(str(OUT/'actual_boundary_source_modules.sobj'));net=load(str(OUT/'network_flat_state.sobj'));K=first['field'];v,N,Y,Z=map(K,K.ring().gens());L=first['physical_full16_basis'].base_ring();X=L.ring().gen();B=first['physical_full16_basis'].matrix_from_rows(keep);Kn=net['field'];vn,Nn,*Vs=map(Kn,Kn.ring().gens());qi=lambda x:(x-1/x)/(vn-1/vn)
    def embed(f):
        def pol(p):
            out=K(0)
            for (a,b,c,d,e),z in p.dict().items():
                if c or d%2 or e%2:raise ArithmeticError('boundary coefficient has odd or born-axis dependence')
                out+=K(z)*v**a*N**b*Y**(d//2)*Z**(e//2)
            return out
        return pol(f.numerator())/pol(f.denominator())
    E=boundary['lower_embedding'].apply_map(embed).change_ring(K);lower={d:M.apply_map(embed).change_ring(K) for d,M in boundary['lower_transports'].items()};born=next(m for m in boundary['birth_modules'] if m['born_axes']==[0]);birth={d:M.apply_map(embed).change_ring(K) for d,M in born['transports'].items()}
    def at(f,x):return K(f.numerator()(x))/f.denominator()(x)
    def shiftN(f):return K(f.numerator()(v,v*N,Y,Z))/f.denominator()(v,v*N,Y,Z)
    # Exact source at color n+1,k1=n+1 in terms of old birth{1} atom.
    col0=matrix(Kn,[[1],[vn**8*Nn**4*qi(vn**5*Nn**2)]]);col1=matrix(Kn,[[1],[-vn**(-4)*Nn**(-2)*qi(vn**5*Nn**2)*qi(vn**2*Nn*Vs[1])/qi(vn**2*Nn/Vs[1])]])
    tail=net['vertex_transports'][2][-1].tensor_product(net['vertex_transports'][3][-1]);creation_gauge=Nn**(-4)*vn**(-6)*qi(vn*Nn)/qi(vn**2*Nn)/qi(vn**3*Nn**2)
    for Vk in Vs[1:]:creation_gauge*=qi(vn*Nn/Vk)/qi(vn**2*Nn*Vk)
    creation16=(creation_gauge*col0.tensor_product(col1).tensor_product(tail)).apply_map(embed).change_ring(K)
    # at-before-shift would also shift the chosen x, so evaluate the shifted
    # polynomial coefficients first and use OLD x=v²N² explicitly.
    def newbasis(f):
        def pol(p):return L.ring()([shiftN(K(c)) for c in p.list()])
        shifted=L(pol(f.numerator()))/pol(f.denominator())
        return at(shifted,v**2*N**2)
    Bnext=B.apply_map(newbasis).change_ring(K);creation44=Bnext*creation16;transports={};flux_lower={}
    for index,d in enumerate([1,2,3]):
        T=first['transports'][index].matrix_from_rows_and_columns(keep,keep);F1=first['first_axis_physical_fluxes'][index].matrix_from_rows(keep);lower_correction=-(F1.apply_map(lambda f:at(f,K(1))).change_ring(K)*E);A=matrix(K,56,56);A[:44,:44]=T;A[:44,44:52]=lower_correction
        if d==3:A[:44,52:56]=creation44
        A[44:52,44:52]=lower[d];A[52:56,52:56]=birth[d];transports[d]=A;flux_lower[d]=lower_correction
    # Actual integrated-state replay, independent of quotient recurrences.
    F=GF(1000003);fv=F(4);actual,ch,top=evaluator(fv,include_channels=True);alphas=[2,-1,2,-3];edges=[(0,),(0,1),(1,2),(2,)]
    @lru_cache(None)
    def qint(m):return (fv**m-fv**(-m))/(fv-fv**(-1))
    @lru_cache(None)
    def fac(m):return prod((qint(j) for j in range(1,m+1)),start=F(1))
    def h(n,k):return F(-1)**k*fac(n-k)/(fac(k)**2*fac(n+k+1))
    def scale(n):return fv**(-2*n*(n+2))/qint(n+1)
    def top0(a,n,ks):return F(-1)**(a*(n+1))*fv**(a*(n+1)*(n+2))*qint(2*n+3)*prod((fac(n+1+k)/fac(n+1-k) for k in ks),start=F(1))
    def physical(n,k1,k2,k3):
        ks=[k1,k2,k3];ss=vector(F,[1])
        for a,es in zip(alphas,edges):ss=vector(F,[x*y for x in ss for y in [ch(a,n,tuple(ks[k] for k in es)),top0(a,n,[ks[k] for k in es])]])
        return ss*scale(n)*h(n,k1)*h(n,k2)*h(n,k3)
    def evalK(f,n,k2,k3):
        xs=[fv,fv**n,fv**(2*k2),fv**(2*k3)];den=f.denominator().change_ring(F)(*xs)
        if not den:raise ArithmeticError('actual integrated coefficient denominator failed')
        return F(f.numerator().change_ring(F)(*xs))/den
    def evalL(f,n,k1,k2,k3):
        def pol(p):return sum((evalK(K(c),n,k2,k3)*fv**(2*k1*i) for i,c in enumerate(p.list())),F(0))
        den=pol(f.denominator())
        if not den:raise ArithmeticError('actual integrated source basis guard failed')
        return F(pol(f.numerator())/den)
    @lru_cache(None)
    def source(n,k2,k3):
        volume=vector(F,44)
        for k1 in range(n+1):volume+=B.apply_map(lambda f:evalL(f,n,k1,k2,k3)).change_ring(F)*physical(n,k1,k2,k3)
        low=vector(F,[1,fv**(2*n*n+4*n)]);negative=F(-1)**n*fv**(-n*n-2*n+k2)*fac(n+k2+1)/fac(n-k2);low*=negative
        for a,ks in [(2,(k2,k3)),(-3,(k3,))]:low=vector(F,[x*y for x in low for y in [ch(a,n,ks),top0(a,n,ks)]])
        low*=scale(n)*h(n,0)*h(n,k2)*h(n,k3);U=F(-1)**(n+1)*fac(2*n+2)/fac(n+1)**2;birthstate=vector(F,[1])
        for a,ks in [(2,(k2,k3)),(-3,(k3,))]:birthstate=vector(F,[x*y for x in birthstate for y in [ch(a,n,ks),top0(a,n,ks)]])
        birthstate*=scale(n)*U*h(n,k2)*h(n,k3)*top0(2,n,[])*top0(-1,n,[k2]);return vector(F,list(volume)+list(low)+list(birthstate))
    checks=[];creationchecks=0
    for n in range(4):
        for k2,k3 in product(range(n+1),repeat=2):
            ss=source(n,k2,k3)
            if creation16.apply_map(lambda f:evalK(f,n,k2,k3)).change_ring(F)*ss[52:56]!=physical(n+1,n+1,k2,k3):raise ArithmeticError('actual born firstface physical16 mapping fails')
            creationchecks+=1
            for d,M in transports.items():
                if d==1 and k2>=n or d==2 and k3>=n:continue
                new=(n+1,k2,k3) if d==3 else (n,k2+1,k3) if d==1 else (n,k2,k3+1)
                if M.apply_map(lambda f:evalK(f,n,k2,k3)).change_ring(F)*ss!=source(*new):raise ArithmeticError(('actual integrated affine56 source mismatch',n,k2,k3,d))
                checks.append(dict(n=n,k2=k2,k3=k3,direction=d))
    report=dict(status='actual_integrated_first_affine56_replayed',volume_definition='z44(n,k2,k3)=sum_k1=0..n firstbasis44(n,k1,k2,k3)*actualweighted16',state_blocks=[44,8,4],lower_module='actual k1=0 positive primitive/negative closed source',birth_module='actual born subset{1} baseline on old k2/k3 box',same_actual_remaining_box=True,other_born_strata_not_padded=True,actual_affine_state_checks=len(checks),actual_creation16_checks=creationchecks,original_upper_doublezero_retained=True,original_lower_firstflux_retained=True,original_color_creation_retained=True,formal_coefficient_field=list(map(str,K.ring().gens())),characteristic_zero_coefficient_construction=True,finite_field_source_checks_only=True,fixed_operator_target_checked=False,kernel_binding_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,actual_source_states=[dict(n=n,k2=k2,k3=k3,state=source(n,k2,k3)) for n in range(4) for k2,k3 in product(range(n+1),repeat=2)],transports=transports,physical_first_basis44=B,actual_lower_embedding=E,first_axis_lower_corrections=flux_lower,born_creation_full16=creation16,born_creation44=creation44,source_checks=checks,source_definition=report['volume_definition'],original_first_artifact='fullincident_boundary13_quotient_formal.sobj',original_boundary_artifact='actual_boundary_source_modules.sobj',report=report),str(OUT/'actual_integrated_first_affine56.sobj'));(OUT/'actual_integrated_first_affine56.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
