"""Genuine pointwise source bridges for the bounded born-target coordinates.

Born{k2} target12 lives on the same k3 box as the actual terminal12 source.
Born{k2,k3} target6 is bound to the actual k2=n face of born{k3} source11.
Single-term channel/factorial ratios are retained explicitly; no fictitious
volume padding or zero/source-independence hypothesis is introduced.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,save,matrix,vector,lcm
from certificate_811_local import OUT


def main():
    start=time.perf_counter(); q=load(str(OUT/'fullincident_boundary13_quotient_formal.sobj'))
    face=load(str(OUT/'actual_integrated_second_terminal_relations.sobj'))
    terminal=load(str(OUT/'actual_integrated_terminal_constraint.sobj'))
    births=load(str(OUT/'actual_integrated_birth_strata.sobj'))
    original=load(str(OUT/'actual_integrated_first_affine56.sobj'))
    K=face['field']; v,N,Y,Z=map(K,K.ring().gens()); L=face['mapped_first_integrand_rows'].base_ring()
    P=L.ring(); X=P.gen(); qi=lambda a:(a-1/a)/(v-1/v)
    def atone(f):
        return K(f.numerator()(v,N,K(1),Z))/f.denominator()(v,N,K(1),Z)
    def convert(f):
        return L(P([atone(K(c)) for c in f.numerator().list()]))/P([atone(K(c)) for c in f.denominator().list()])
    Bborn=q['incident_basis'].matrix_from_rows_and_columns([2,4,8,10,11],[1,3]).apply_map(convert).change_ring(L)
    ratio=L(v**2*N**2*X-1)/(v**2*N**2-X)
    mapped=Bborn*ratio; old=face['mapped_first_integrand_rows']
    D=lcm([f.denominator() for f in old.list()+mapped.list()]); degree=max(P(f*D).degree() for f in old.list()+mapped.list())
    def coeff(A): return matrix(K,[[P(f*D)[i] for f in row for i in range(degree+1)] for row in A.rows()])
    C=coeff(old); target=coeff(mapped); piv=list(C.transpose().pivots()); basis=C.matrix_from_rows(piv)
    cols=list(basis.pivots()); pivot=basis.matrix_from_columns(cols); inv=pivot.inverse()
    if inv*pivot!=matrix.identity(K,len(piv)) or pivot*inv!=matrix.identity(K,len(piv)):
        raise ArithmeticError('actual cross-face pointwise pivot inverse fails')
    reduced=target.matrix_from_columns(cols)*inv
    if reduced*basis!=target or reduced.change_ring(L)*old.matrix_from_rows(piv)!=mapped:
        raise ArithmeticError('actual born base-pole pointwise source reconstruction fails')
    C10=matrix(K,5,10)
    for j,i in enumerate(piv):C10[:,i]=reduced.column(j)
    rk3=(v**2*N**2*Z-1)/(v**2*N**2-Z)
    c2=v**2*N**2*qi(v**2*N**2)*qi(v**3*N**2)**2/qi(v*N)**2*rk3
    child2=-v**4*N**4*qi(v**2*N**2)*qi(v**3*N**2)/qi(v*N)**2*rk3
    H2=matrix(K,12,44)
    for i in range(5):
        for tail in range(2):
            for j in range(10):H2[2*i+tail,4*j+tail]=c2*C10[i,j]
    for tail in range(2):H2[10+tail,40+tail]=child2
    E2=H2*terminal['physical44_embedding']
    c23=v**(-2)*N**(-2)*qi(v**2*N**2)*qi(v**3*N**2)/qi(v*N)**2
    child23=-qi(v**2*N**2)/qi(v*N)**2
    E23=matrix(K,6,11);E23[:5,:10]=c23*C10;E23[5,10]=child23
    b2=next(s for s in births['strata'] if set(s['born_axes'])=={1})
    b3=next(s for s in births['strata'] if set(s['born_axes'])=={2})
    b23=next(s for s in births['strata'] if set(s['born_axes'])=={1,2})
    born2indices=[0,1,4,5,6,7,10,11,12,13,20,21]
    born23indices=[0,2,3,5,6,10]
    born3indices=[0,1,2,4,5,6,7,8,10,11,15]
    F=GF(1000003);fv=F(4); checks2=0; checks23=0
    def ev(f,n,k3=0):
        xs=[fv,fv**n,F(1),fv**(2*k3)];den=f.denominator().change_ring(F)(*xs)
        if not den:raise ArithmeticError('actual bridge original denominator fails')
        return F(f.numerator().change_ring(F)(*xs))/den
    for r in b2['actual_source_states']:
        n=r['n'];k3=r['indices'][2];oldr=next(a for a in original['actual_source_states'] if a['n']==n and a['k2']==n and a['k3']==k3)
        oldstate=vector(F,list(oldr['state'][:40])+list(oldr['state'][52:56]))
        small=vector(F,[oldstate[i] for i in terminal['retained_indices']])
        actual=vector(F,[r['state'][i] for i in born2indices])
        if E2.apply_map(lambda f:ev(f,n,k3)).change_ring(F)*small!=actual:
            raise ArithmeticError(('actual born2/terminal12 cross-face source mismatch',n,k3))
        checks2+=1
    for r in b23['actual_source_states']:
        n=r['n'];oldr=next(a for a in b3['actual_source_states'] if a['n']==n and a['indices'][1]==n)
        oldstate=vector(F,[oldr['state'][i] for i in born3indices]);actual=vector(F,[r['state'][i] for i in born23indices])
        if E23.apply_map(lambda f:ev(f,n)).change_ring(F)*oldstate!=actual:
            raise ArithmeticError(('actual born23/born3-terminal11 cross-face source mismatch',n))
        checks23+=1
    def pol(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in p.dict().items()]
    def frac(f):return dict(numerator=pol(f.numerator()),denominator=pol(f.denominator()))
    def mat(A):return dict(rows=A.nrows(),columns=A.ncols(),entries=[[frac(f) for f in row] for row in A.rows()])
    report=dict(status='actual_born_target_cross_face_source_bridges_replayed',
                exact_pointwise_first_integrand_reconstruction=True,pointwise_basis_rank=len(piv),
                born2_target_dimension=12,terminal_source_dimension=12,
                born23_target_dimension=6,born3_terminal_source_dimension=11,
                actual_born2_terminal12_checks=checks2,actual_born23_born3_terminal_checks=checks23,
                source_domains='born2 and terminal12 share0<=k3<=n; born23 equals an actual endpoint row of born3 on k2=n',
                factorial_ratio_source_binding_kernel_complete=False,
                pointwise_coefficient_algebra_characteristic_zero=True,
                source_checks_specialized_only=True,ann_all_proved=False,
                seconds=time.perf_counter()-start)
    artifact=dict(field=K,pointwise_original_terminal_rows=old,pointwise_born_rows=Bborn,
                  pointwise_incident_ratio=ratio,pointwise_commonD=D,pointwise_coefficients=C10,
                  pointwise_pivot=pivot,pointwise_pivot_inverse=inv,
                  born2_volume_ratio=c2,born2_child_ratio=child2,
                  born2_selected_affine_indices=born2indices,born2_to_terminal12=E2,
                  born23_volume_ratio=c23,born23_child_ratio=child23,
                  born23_selected_affine_indices=born23indices,
                  born3_selected_affine_indices=born3indices,born23_to_born3_terminal11=E23,
                  report=report)
    save(artifact,str(OUT/'actual_integrated_birth_terminal_bridge.sobj'))
    portable=dict(schema='actual.integrated.birth.terminal.bridge.v1',variables=list(map(str,K.ring().gens())),
                  born2_to_terminal12=mat(E2),born23_to_born3_terminal11=mat(E23),
                  pointwise_coefficients=mat(C10),pointwise_original_terminal_rows_reference='actual_integrated_second_terminal_relations.sobj',
                  born2_volume_ratio=frac(c2),born2_child_ratio=frac(child2),
                  born23_volume_ratio=frac(c23),born23_child_ratio=frac(child23),
                  incident_ratio='(v²N²*X1-1)/(v²N²-X1)',
                  source_factorial_recipe='single-term readouts at index n; cancel U(n)/H(n,n), qfac(2n), qfac(2n+1), and qfac(2n+2) before recording the rational ratios',
                  original_denominator_guards=[pol(f.denominator()) for A in [E2,E23,pivot,inv,C10] for f in A.list() if f],report=report)
    (OUT/'actual_integrated_birth_terminal_bridge.json').write_text(json.dumps(portable,separators=(',',':'))+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
