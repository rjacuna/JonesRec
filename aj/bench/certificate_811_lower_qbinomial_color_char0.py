"""Exact three-row q-binomial source relay and bounded28-row fiber test.

The auxiliary alpha3 state is a genuine finite source with its true top.
Its two columns are eliminated from three actual-source color relations.
The unchanged raw operator is used only for a later finite-field projection.
"""
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT/'aj'), str(ROOT/'aj/bench')]
from sage.all import QQ, GF, PolynomialRing, matrix, vector, load
from certificate_811_local import OUT
from certificate_811_integrated_augmented_source_relations import origin, atomic_save
from certificate_811_lower_qbinomial_color_pilot import GROUPS

RAW_SHA = '519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'
PILOT_SHA = '7b39e0b0484e7b5664dc7a20d0e65037ee22641f19b0c706a2bda6d259e9b24c'


def main():
    started = time.perf_counter()
    facepath = OUT/'actual_integrated_second_face_sources.json'
    pilotpath = OUT/'actual_lower_qbinomial_color_first8_pilot.json'
    if origin(pilotpath)['sha256'] != PILOT_SHA:
        raise ValueError('immutable cheap q-binomial pilot changed')
    face, pilot = json.loads(facepath.read_text()), json.loads(pilotpath.read_text())
    if origin(facepath) != pilot['sources'][0]:
        raise ValueError('original lower44 color provenance changed')
    rawpath = ROOT/'out/qholo/8_11_ahat.json'
    if origin(rawpath)['sha256'] != RAW_SHA:
        raise ValueError('immutable raw target changed')
    P = PolynomialRing(QQ, ['v','N']);F = P.fraction_field();v,N = map(F,P.gens())
    qi = lambda x: (x-1/x)/(v-1/v)
    def literal(rec):
        def p(terms):
            return sum((F(QQ(a)/QQ(b))*v**e[0]*N**e[1] for e,a,b in terms),F(0))
        return p(rec['numerator'])/p(rec['denominator'])
    original = face['lower_transports']['3']['entries']
    M = matrix(F, [[literal(original[4*g][4*k]) for k in range(11)] for g in GROUPS])
    C = v**6*N**4-1;T = v**4*N**2-1
    E = matrix(F,11,8)
    for i,g in enumerate(GROUPS):E[g,i] = 1
    E[3,1],E[3,2] = -1,v**4*N**2/C
    E[8,4],E[8,6] = -1,v**4*N**2/C
    E[9,5],E[9,6] = -C/(v**2*N**2*T),v**2/T
    outside = v**(-6)*N**(-4)*(qi(v*N)/qi(v**2*N))**3
    A = M*E/outside
    g = -v**(-3)*N**(-2)
    alpha = matrix(F, [[g,g],[0,v**9*N**4*qi(v**5*N**2)/qi(v**3*N**2)]])
    D = matrix(F,10,10);D[:8,:8] = A;D[8:,8:] = alpha
    def shift(f):return F(f.numerator()(v,v*N))/f.denominator()(v,v*N)
    seed = vector(F,[1]+[0]*7+[-1,0])
    rows = matrix(F,[seed,seed*D,seed*D.apply_map(shift)*D])
    auxiliary = rows[:,8:]
    kernel = auxiliary.left_kernel().basis_matrix()
    if kernel.nrows()!=1 or rows.rank()!=3:
        raise ArithmeticError('generic three-row genuine source relay changed rank')
    weights = kernel.row(0)
    row = weights*rows
    scale = row[5]
    if not scale:
        raise ArithmeticError('actual self moment coefficient vanished generically')
    weights /= scale;row /= scale
    if row[:8]!=vector(F,[0,0,0,0,0,1,0,row[7]]) or any(row[8:]):
        raise ArithmeticError('genuine auxiliary elimination retains an unexpected source coordinate')
    coefficient = row[7]
    pure = row[:8]
    transported = pure.apply_map(shift)*A
    transport = transported[5]
    if transported != transport*pure:
        raise ArithmeticError('the new pointwise source row is not an exact color eigenrow')
    def terms(a):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(a.dict().items())]
    def factors(a):
        if not a:return dict(unit_numerator='0',unit_denominator='1',factors=[])
        f = a.factor();unit = QQ(f.unit());rebuilt = P(unit)
        records=[]
        for b,m in f:rebuilt*=b**m;records.append(dict(polynomial=terms(b),multiplicity=int(m)))
        if rebuilt!=a:raise ArithmeticError('signed generic source factor replay failed')
        return dict(unit_numerator=str(unit.numerator()),unit_denominator=str(unit.denominator()),factors=records)
    def fraction(f):return dict(numerator=terms(f.numerator()),denominator=terms(f.denominator()),
        exact_signed_numerator_factor_recipe=factors(f.numerator()),exact_signed_denominator_factor_recipe=factors(f.denominator()))
    finite = GF(1000003)
    def at(f):
        a=f.numerator().change_ring(finite)(finite(4),finite(16));b=f.denominator().change_ring(finite)(finite(4),finite(16))
        if not b:raise ArithmeticError('retained exact source fraction has a pole at fixed fiber')
        return finite(a)/b
    p8 = pure.apply_map(at).change_ring(finite)
    if p8!=vector(finite,pilot['pure_lower8_rows'][0]['row8']):
        raise ArithmeticError('generic source row differs from independently defined modular pilot')
    chartpath=OUT/'actual_integrated_lower_symmetry_closure52_chart_char0.sobj'
    oldpath=OUT/'actual_integrated_augmented_source_relation_projection_lower_symmetry_through4_n2.sobj'
    sourcepath=OUT/'actual_integrated_augmented_color1319_n2.sobj'
    targetpath=OUT/'actual_integrated_raw_row_collection_n2_rows8_at_2.sobj'
    chart,old,source,target=[load(str(p)) for p in [chartpath,oldpath,sourcepath,targetpath]]
    oldbasis=old['relation_matrix'].matrix_from_rows(old['independent_relation_rows'])
    B52=chart['basis52x174'].apply_map(at).change_ring(finite)
    R174=matrix(finite,4,174)
    for t in range(4):
        for i,c in enumerate(p8):R174[t,130+4*i+t]=c
    relations=[];recipes=[]
    for label,offset in [('ordinary'+str(j),j*174) for j in range(6)]+[('actual_lower174',1068)]:
        for t in range(4):
            r=vector(finite,1319)
            for i,c in enumerate(p8):r[offset+130+4*i+t]=c
            relations.append(r);recipes.append(dict(bank=label,bank_start=offset,tail_coordinate=t,
                actual_self_moment_coordinate=offset+150+t,true_child_coordinate=offset+158+t))
    Hnew=matrix(finite,relations);actual=source['actual_old1319']
    if any(Hnew*actual):raise ArithmeticError('new pointwise source lifts fail independently defined actual1319 source')
    joined=oldbasis.stack(Hnew);independent=list(joined.transpose().pivots());basis=joined.matrix_from_rows(independent)
    cols=list(basis.pivots());inverse=basis.matrix_from_columns(cols).inverse()
    U=matrix(finite,[target['rows'][i] for i in target['target_base_colors']])
    projections=matrix(finite,[r-vector(finite,[r[j] for j in cols])*inverse*basis for r in U.rows()])
    if any(projections*actual):raise ArithmeticError('projection loses actual target/source contraction')
    Bplus=B52.stack(R174)
    report=dict(schema='actual.lower.first.qbinomial.color.char0.and.lift.v1',coefficient_field='QQ(v,N)',
        source_identity='first8[5]+selfChildCoefficient(v,N)*first8[7]=0',
        source_derivation='three actual q-binomial readout/color relations; eliminate only the genuine alpha3 finite-source/top columns',
        alpha3_auxiliary_columns=[8,9],joint_three_row_rank=3,pure_lower8_rank=1,
        exact_joint_elimination_coordinate_checks=10,exact_pointwise_color_closure_checks=8,
        actual_first_created_child_retained=True,actual_first_lower_and_upper_scope_retained=True,
        pure_lower8_exact_coefficient=fraction(coefficient),pure_lower8_exact_color_multiplier=fraction(transport),
        exact_auxiliary_elimination_weights=[fraction(f) for f in weights],
        exact_joint_source_rows=[[fraction(f) for f in r] for r in rows.rows()],
        original_lower8_color_needed_rows={str(i):[fraction(f) for f in A.row(i)] for i in [0,3,5,7]},
        alpha3_actual_color2=[[fraction(f) for f in r] for r in alpha.rows()],
        outside_color_ratio=fraction(outside),original_lower8_groups=GROUPS,
        exact_denominator_factor_recipes_retained=True,
        lower32_tensor_source_identity_kernel_obligation=True,
        qbinomial_seed_kernel_already_exists='LowerQBinomialSource811.actual_lower_transform',
        color_source_kernel_instantiation_and_original_fraction_reflection_open=True,
        pointwise_guard_kernel_certificates_complete=False,
        singular_initial_color_requires_original_source_branch=True,
        finite_field_lift=dict(field=dict(prime=1000003,v=4,n=2),source_blocks=[1068,174,55,11,11],
            lifted_rows=28,exact_lift_rank=int(Hnew.rank()),actual_source_contractions_zero=True,
            lower52_rank=52,lower52_plus_four_new_rows_rank=int(Bplus.rank()),
            pure_four_lower_rows_outside52=int(Bplus.rank())-52,
            old_relation_rank=int(oldbasis.nrows()),new_relation_rank=len(independent),
            independent_added_relations=len(independent)-oldbasis.nrows(),
            raw_target_prefix_ranks=[int(projections[:j,:].rank()) for j in range(1,9)],
            raw_target_projected_nonzero=[sum(bool(x) for x in r) for r in projections.rows()],
            literal_lift_recipes=recipes),
        raw_operator_sha256=RAW_SHA,raw_operator_literal_rows=457100,raw_target_divided=False,
        generic_target_invariant_collection_proved=False,independent_target_vanishing_premise=False,
        ann_all_proved=False,inputs=[origin(p) for p in [facepath,pilotpath,chartpath,oldpath,sourcepath,targetpath]],
        seconds=time.perf_counter()-started)
    stem='actual_lower_qbinomial_color_first8_char0'
    sobj=OUT/(stem+'.sobj');atomic_save(sobj,dict(field=F,pointwise_row8=pure,source_color_multiplier=transport,
        joint_source_rows3x10=rows,joint_source_elimination_weights=weights,lower8_color=A,
        lifted_source_rows28=Hnew,joined_relation_basis=basis,pivot_columns=cols,pivot_inverse=inverse,
        unchanged_raw_target_projection=projections,report=report))
    report['artifact']=origin(sobj);report['atomic_literal_readback']=True
    destination=OUT/(stem+'.json')
    if destination.exists():raise ValueError('preserve immutable exact q-binomial source/lift recipe')
    destination.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(path=str(destination),sha256=origin(destination)['sha256'],
        exact_coefficient=str(coefficient),finite_field_lift=report['finite_field_lift'],seconds=report['seconds'])),flush=True)


if __name__=='__main__':main()
