"""Actual k3=n source44 and coupled174 endpoint bound to the born3 k2 box.

The original tail vertices are single-term channels at their incident k3=n.
Keep the resulting genuine finite k2 integral and its lower/upper source
values; never pad the born3 box into the old k3 box or set a source to zero.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,save,matrix,vector
from certificate_811_local import OUT


def main():
    start=time.perf_counter();first=load(str(OUT/'actual_integrated_first_affine56.sobj'))
    births=load(str(OUT/'actual_integrated_birth_strata.sobj'));born3=next(s for s in births['strata'] if set(s['born_axes'])=={2})
    q=load(str(OUT/'fullincident_boundary13_quotient_formal.sobj'))
    lower=load(str(OUT/'actual_integrated_second_lower_relations.sobj'));terminal=load(str(OUT/'actual_integrated_terminal_constraint.sobj'))
    K=first['field'];v,N,Y,Z=map(K,K.ring().gens());L=first['physical_first_basis44'].base_ring();R=L.ring();X=R.gen()
    qi=lambda a:(a-1/a)/(v-1/v)
    ratio2=v**(-4)*N**(-4)/qi(v**3*N**2)*(v**2*N**2-Y)/(v**2*N**2*Y-1)
    ratio3=-v**6*N**6/qi(v**3*N**2)
    outside=-qi(v*N)**2/qi(v**2*N**2)
    tail=outside*vector(K,[ratio2*ratio3,ratio2,ratio3,K(1)])
    physical=matrix(K,16,4)
    for first_channel in range(4):
        for last_channel in range(4):physical[4*first_channel+last_channel,first_channel]=tail[last_channel]
    def endpoint(f):
        def pol(p):return R([K(c.numerator()(v,N,Y,N**2))/c.denominator()(v,N,Y,N**2) for c in p.list()])
        return L(pol(f.numerator()))/pol(f.denominator())
    incident_indices=[0,1,2,4,5,6,7,8,10,11]
    original_mapped=first['physical_first_basis44'].matrix_from_rows(list(range(40))).apply_map(endpoint)*physical.change_ring(L)
    volume=matrix(K,40,13)
    for i,old_basis in enumerate(incident_indices):
        for t in range(4):volume[4*i+t,old_basis]=tail[t]
    if original_mapped!=volume.change_ring(L)*q['incident_basis']:
        raise ArithmeticError('actual original k3 endpoint first integrand reconstruction fails')
    E=matrix(K,44,11)
    for i in range(10):
        for t in range(4):E[4*i+t,i]=tail[t]
    for t in range(4):E[40+t,10]=tail[t]
    selected=[0,1,2,4,5,6,7,8,10,11,15]
    if selected!=[int(s) for s in selected]:raise ArithmeticError('actual born3 source indices are not literal')
    def sub(f,y):
        den=f.denominator()(v,N,y,Z)
        if not den:raise ArithmeticError('actual endpoint face denominator identically zero')
        return K(f.numerator()(v,N,y,Z))/den
    lower32=E.matrix_from_rows(lower['retained_indices']).apply_map(lambda f:sub(f,K(1)))
    terminal12=E.matrix_from_rows(terminal['retained_indices']).apply_map(lambda f:sub(f,N**2))
    F=GF(1000003);fv=F(4)
    def ev(f,n,k2):
        xs=[fv,fv**n,fv**(2*k2),F(1)];den=f.denominator().change_ring(F)(*xs)
        if not den:raise ArithmeticError('actual third endpoint bridge original lattice guard fails')
        return F(f.numerator().change_ring(F)(*xs))/den
    source_states={(r['n'],r['k2'],r['k3']):vector(F,list(r['state'][:40])+list(r['state'][52:56])) for r in first['actual_source_states']}
    source_checks=0
    for r in born3['actual_source_states']:
        n=r['n'];k2=r['indices'][1];actual=source_states[n,k2,n];small=vector(F,[r['state'][i] for i in selected])
        if E.apply_map(lambda f:ev(f,n,k2)).change_ring(F)*small!=actual:
            raise ArithmeticError(('actual k3=n source44 differs from genuine born3 source11',n,k2))
        source_checks+=44
    chart=load(str(OUT/'actual_integrated44_second_quotient_n2.sobj'));B=chart['retained_physical44_basis'];Lf=B.base_ring();Rf=Lf.ring();Kf=Rf.base_ring();Yf=Rf.gen()
    def fiber(f):
        def pol(p):
            ans=Rf(0)
            for (a,b,c,d),co in p.dict().items():
                if d:raise ArithmeticError('actual third endpoint bridge retains k3 variable')
                ans+=F(co)*fv**a*(fv**2)**b*Yf**c
            return ans
        return Lf(pol(f.numerator()))/pol(f.denominator())
    endpoint_integrand130=B*E.apply_map(fiber).change_ring(Lf)
    total=vector(F,130)
    def at_fiber(f,k2):
        g=f.numerator()(fv**(2*k2))/f.denominator()(fv**(2*k2))
        den=g.denominator()(F(1))
        if not den:raise ArithmeticError('actual endpoint summed bridge coefficient guard fails')
        return F(g.numerator()(F(1)))/den
    for r in born3['actual_source_states']:
        if r['n']!=2:continue
        k2=r['indices'][1];small=vector(F,[r['state'][i] for i in selected])
        total+=endpoint_integrand130.apply_map(lambda f:at_fiber(f,k2)).change_ring(F)*small
    ledger=load(str(OUT/'actual_second_finite_sum_ledger_n2.sobj'))
    endpoint_state=next(s for s in ledger['second_integrated_source_states'] if s['k3']==2)
    if total!=endpoint_state['state']:raise ArithmeticError('actual third endpoint quotient130 differs from separate born3 finite k2 box')
    def pol(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in p.dict().items()]
    def frac(f):return dict(numerator=pol(f.numerator()),denominator=pol(f.denominator()))
    def mat(A):return dict(rows=A.nrows(),columns=A.ncols(),entries=[[frac(f) for f in row] for row in A.rows()])
    report=dict(status='actual_third_endpoint_source_bound_to_born3_box_replayed',pointwise_original_first_integrand_coordinate_replays=160,actual_n0_to_n3_source44_coordinate_replays=source_checks,actual_n2_endpoint130_finite_box_coordinate_replays=130,source_dimensions=[44,11,130,32,12],actual_terminal_source='quotient130 is a finite k2 sum of rational rows on born3 source11; lower32 uses its true k2=0 value; terminal12 uses its true k2=n value',original_two_boxes_and_both_faces_retained=True,pointwise_coefficient_algebra_characteristic_zero=True,finite_box_checks_characteristic_zero=False,canonical_singular_third_flux_extension_not_inferred=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    input_artifacts=[dict(path=str(OUT/stem),sha256=hashlib.sha256((OUT/stem).read_bytes()).hexdigest()) for stem in ['actual_integrated_first_affine56.sobj','actual_integrated_birth_strata.sobj','fullincident_boundary13_quotient_formal.sobj','actual_integrated44_second_quotient_n2.sobj']]
    artifact=dict(field=K,input_artifacts=input_artifacts,original_first_basis40_before_endpoint=first['physical_first_basis44'].matrix_from_rows(list(range(40))),physical_endpoint16_to_born3_atom4=physical,positive_middle_single_term_ratio=ratio2,negative_leaf_single_term_ratio=ratio3,weighted_tail_factor=outside,endpoint44_to_born3_source11=E,endpoint_lower32_to_born3_lower11=lower32,endpoint_terminal12_to_born3_terminal11=terminal12,original_pointwise_mapped_first_integrands=original_mapped,pointwise_volume40_to_born3_basis13=volume,born3_selected_affine_indices=selected,endpoint_quotient130_born3_integrand=endpoint_integrand130,report=report)
    save(artifact,str(OUT/'actual_integrated_third_endpoint_bridge.sobj'))
    portable=dict(schema='actual.third.endpoint.born3.source.bridge.v1',input_artifacts=input_artifacts,original_first_basis_rows_before_endpoint=list(range(40)),original_first_basis_and_preproduct_guards_retained_in_referenced_source=True,variables=list(map(str,K.ring().gens())),positive_middle_single_term_ratio=frac(ratio2),negative_leaf_single_term_ratio=frac(ratio3),weighted_tail_factor=frac(outside),endpoint44_to_born3_source11=mat(E),endpoint_lower32_to_born3_lower11=mat(lower32),endpoint_terminal12_to_born3_terminal11=mat(terminal12),derived_bridge_guard_denominators=[pol(f.denominator()) for A in [E,lower32,terminal12] for f in A.list() if f],source_factorial_ratio_recipe='at k3=n, qfac(2n+1)^2 times H(n,n)/U(n)=-qn(n+1)^2/qn(2n+2); each forced tail top gains qfac(2n+1)',report=report)
    (OUT/'actual_integrated_third_endpoint_bridge.json').write_text(json.dumps(portable,separators=(',',':'))+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
