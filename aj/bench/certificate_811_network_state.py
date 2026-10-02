"""Assemble actual Newton-network vertex states into sixteen coordinates.

Leaf laws and two-index vertex laws are source-derived, not reconstructed
output recurrences. Exact local transport compatibility is checked; explicit
source replay checks the assembled state. Full fixed-Ahat flux is still open.
"""
import json
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,matrix,vector,load,save
from certificate_811_local import OUT
from certificate_811_channels import setup
from certificate_811_network import evaluator
from newton_channel_stage import setup as setup_leaf_problem


def leaf(alpha):
    channel='e' if alpha==2 else 'c'
    p,_=setup_leaf_problem(channel)
    cert=load(str(ROOT/f'out/holonomic_source/5_2_newton_{channel}_order2_degree16.sobj'))
    if not p.verify(cert['coefficients'],cert['certificates']):
        raise ArithmeticError('existing leaf component certificate does not replay')
    K=p.K;T=K.ring();v,N,V=map(K,T.gens());qi=lambda x:(x-1/x)/(v-1/v)
    def shift(f,i):
        xs=list(map(K,T.gens()));xs[i]*=v
        f=K(f);return K(f.numerator()(*xs))/f.denominator()(*xs)
    sk=lambda f:shift(f,2);sn=lambda f:shift(f,1)
    a=list(map(K,cert['coefficients']))
    rktop=qi(v**2*N*V)*qi(v*N/V)
    D=v*N
    rntop=(-1 if alpha%2 else 1)*v**(2*alpha)*D**(2*alpha)*qi(v**3*D**2)/qi(v*D**2)*\
          qi(v*D*V)/qi(v*D/V)
    Mk=matrix(K,[[0,1,0],[-a[0]/a[2],-a[1]/a[2],0],[0,0,rktop]])
    Mn=matrix(K,[[1,0,1],[0,1,rktop],[0,0,rntop]])
    H=Mk.apply_map(sn)*Mn-Mn.apply_map(sk)*Mk
    constraint=next(row for row in H.rows() if any(row))
    if not constraint[1]:raise ArithmeticError('leaf source chart has no middle pivot')
    embed=matrix(K,[[1,0],[-constraint[0]/constraint[1],-constraint[2]/constraint[1]],[0,1]])
    m=(Mk*embed).matrix_from_rows([0,2]);n=(Mn*embed).matrix_from_rows([0,2])
    if Mk*embed!=embed.apply_map(sk)*m or Mn*embed!=embed.apply_map(sn)*n:
        raise ArithmeticError('leaf source coordinate chart does not close')
    if m.apply_map(sn)*n!=n.apply_map(sk)*m:
        raise ArithmeticError('leaf source transports are not flat')
    return K,[m,n]


def tensor(matrices):
    out=matrices[0]
    for M in matrices[1:]:out=out.tensor_product(M)
    return out


def setup_network():
    T=PolynomialRing(QQ,names=('v','N','V1','V2','V3'));K=T.fraction_field()
    v,N,V1,V2,V3=map(K,T.gens())
    locals=[]
    for alpha,coordinates in [(2,[V1]),(-1,[V1,V2]),(2,[V2,V3]),(-3,[V3])]:
        if len(coordinates)==1:
            field,transports=leaf(alpha)
        else:
            r=load(str(OUT/f'channel_{alpha}_flat_state.sobj'))
            transports=r['source_chart_transports'];field=transports[0].base_ring()
        images=[v,N]+coordinates
        def embed(f):
            f=field(f);return K(f.numerator()(*images))/f.denominator()(*images)
        locals.append([M.apply_map(embed).change_ring(K) for M in transports])
    I=matrix.identity(K,2)
    Mk1=tensor([locals[0][0],locals[1][0],I,I])
    Mk2=tensor([I,locals[1][1],locals[2][0],I])
    Mk3=tensor([I,I,locals[2][1],locals[3][0]])
    Mn=tensor([M[-1] for M in locals])
    qi=lambda x:(x-1/x)/(v-1/v)
    rn=N**(-4)*v**(-6)*qi(v*N)/qi(v**2*N)
    for V in [V1,V2,V3]:rn*=qi(v*N/V)/qi(v**2*N*V)
    rk=[-1/(qi(v*V)**2*qi(N/V)*qi(v**2*N*V)) for V in [V1,V2,V3]]
    return K,locals,[Mk1,Mk2,Mk3,Mn],rn,rk


def main():
    start=time.perf_counter();K,locals,transports,rn,rk=setup_network()
    F=GF(1000003);v=F(2);_,Z,top=evaluator(v,include_channels=True)
    def state(n,ks):
        k1,k2,k3=ks
        points=[(2,(k1,)),(-1,(k1,k2)),(2,(k2,k3)),(-3,(k3,))]
        s=vector(F,[1])
        for alpha,incident in points:
            values=[Z(alpha,n,incident),top(alpha,n,incident)]
            s=vector(F,[a*b for a in s for b in values])
        return s
    checks=0
    for n in range(5):
        for k1 in range(n+1):
            for k2 in range(n+1):
                for k3 in range(n+1):
                    ks=[k1,k2,k3]
                    args=[v,v**n]+[v**k for k in ks]
                    def entry(f):
                        return F(f.numerator().change_ring(F)(*args))/f.denominator().change_ring(F)(*args)
                    s=state(n,ks)
                    for i,M in enumerate(transports):
                        new=list(ks);newn=n
                        if i<3:new[i]+=1
                        else:newn+=1
                        actual=M.apply_map(entry).change_ring(F)*s
                        if actual!=state(newn,new):raise ArithmeticError(('network source transition',n,ks,i))
                        checks+=1
    save(dict(field=K,vertex_transports=locals,transports=transports,scalar_color_ratio=rn,
              scalar_index_ratios=rk,dimension=16,source_coordinate=0,
              all_color_source_identification_proved=False,source_state_laws_proved_in_Lean=False),
         str(OUT/'network_flat_state.sobj'))
    report=dict(state_dimension=16,vertex_dimensions=[2,2,2,2],index_coordinates=['k1','k2','k3'],
                exact_local_flatness_verified=True,modular_actual_source_transport_checks=checks,
                prime=1000003,v=2,seconds=time.perf_counter()-start,
                all_color_source_identification_proved=False,source_state_laws_proved_in_Lean=False,
                fixed_Ahat_flux_found=False,ann_all_proved=False)
    (OUT/'network_flat_state.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
