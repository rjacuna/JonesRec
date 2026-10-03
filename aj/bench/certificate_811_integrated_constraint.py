"""Exact source-curvature generators/elimination of integrated affine56.

All rational guards retained. Char0 rank/coverage are certified by explicit
inverse and reconstruction identities; actual source use still requires
transport/source binding and endpoint scope proofs, never state independence.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,save,matrix
from certificate_811_local import OUT

def main():
    start=time.perf_counter();data=load(str(OUT/'actual_integrated_first_affine56.sobj'));curv=load(str(OUT/'actual_integrated_affine56_curvature.sobj'));C=next(r['curvature'] for r in curv['records'] if r['report']['directions']==[1,3]);K=data['field'];v,N,Y,Z=map(K,K.ring().gens());rows=[0,1,2,3];piv=[40,41,42,43];D=C.matrix_from_rows_and_columns(rows,piv);inverse=D.inverse()
    if inverse*D!=matrix.identity(K,4) or D*inverse!=matrix.identity(K,4):raise ArithmeticError('char0 curvature pivot inverse mismatch')
    G=inverse*C.matrix_from_rows(rows)
    if G.matrix_from_columns(piv)!=matrix.identity(K,4) or C.matrix_from_columns(piv)*G!=C:raise ArithmeticError('char0 rank4 generator coverage failed')
    keep=[j for j in range(56) if j not in piv];E=matrix(K,56,52)
    for j,k in enumerate(keep):E[k,j]=1
    for j,k in enumerate(piv):E[k,:]=-G.matrix_from_columns(keep).row(j)
    if any((G*E).list()) or any((C*E).list()):raise ArithmeticError('source constraint elimination failed')
    F=GF(1000003)
    def ev(f,xs):
        den=f.denominator().change_ring(F)(*xs)
        if not den:raise ArithmeticError('normalized source generator denominator failed')
        return F(f.numerator().change_ring(F)(*xs))/den
    facechecks=[]
    for actual in data['actual_source_states']:
        n,k2,k3=actual['n'],actual['k2'],actual['k3'];xs=[F(4),F(4)**n,F(4)**(2*k2),F(4)**(2*k3)]
        if any(G.apply_map(lambda f:ev(f,xs)).change_ring(F)*actual['state']):raise ArithmeticError('normalized actual source relation fails including lower/upper face')
        facechecks.append(dict(n=n,k2=k2,k3=k3,includes_unsupported_curvature_face=k2==n))
    def shift(f,d):
        xs=[v,v*N if d==3 else N,v**2*Y if d==1 else Y,v**2*Z if d==2 else Z]
        return K(f.numerator()(*xs))/f.denominator()(*xs)
    transitions={};defects={};stability=[]
    for d,M in data['transports'].items():
        provisional=M*E;T=provisional.matrix_from_rows(keep);H=provisional-E.apply_map(lambda f:shift(f,d))*T;positions=[(a,b) for a in range(56) for b in range(52) if H[a,b]];transitions[d]=T;defects[d]=H;rec=dict(direction=d,exact_stability=not positions,nonzero_defect_positions=positions,seconds=time.perf_counter()-start);stability.append(rec);print(json.dumps(rec),flush=True)
    blocks=[]
    for r in range(4):blocks.append(dict(row=r,nonzero=[dict(coordinate=j,value=str(G[r,j])) for j in range(56) if G[r,j]]))
    def pol(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in p.dict().items()]
    def frac(f):return dict(numerator=pol(f.numerator()),denominator=pol(f.denominator()))
    def mat(A):return [[frac(f) for f in row] for row in A.rows()]
    report=dict(status='exact_char0_rank4_curvature_generators',rank_characteristic_zero=4,pivot_rows=rows,pivot_columns=piv,explicit_two_sided_inverse_checked=True,full_curvature_generator_coverage_checked=True,actual_source_elimination_identity_checked=True,retained_state_dimension=52,all_three_transport_stability=all(r['exact_stability'] for r in stability),stability=stability,normalized_actual_source_checks_including_endpoints=len(facechecks),curvature_source_proof_scope='k2<n, k3<=n; color followed by k2 and k2 followed by color both have actual guarded laws',normalized_relation_endpoint_extension_kernel_proved=False,source104_face_bindings_still_required=True,no_annihilation_or_state_independence_premise=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(generator=G,pivot=D,pivot_inverse=inverse,elimination_embedding=E,retained_indices=keep,reduced_transports=transitions,stability_defects=defects,original_curvature=C,source_checks=facechecks,report=report),str(OUT/'actual_integrated_affine56_constraint.sobj'));portable=dict(schema='actual.source.curvature.constraint.v1',variables=list(map(str,K.ring().gens())),generator=mat(G),pivot=mat(D),pivot_inverse=mat(inverse),elimination_embedding=mat(E),retained_indices=keep,generator_original_denominator_guards=[pol(f.denominator()) for f in G.list() if f],original_curvature_record=[1,3],source_scope=report['curvature_source_proof_scope'],report=report);(OUT/'actual_integrated_affine56_constraint.json').write_text(json.dumps(portable,separators=(',',':'))+'\n');print(json.dumps({k:value for k,value in report.items() if k!='stability'}),flush=True)
if __name__=='__main__':main()
