"""Compare completed raw16 modulo kernel45 separately from pilot384.

No new actual color fibers are constructed here.  This bounded readback keeps
the frozen original raw16, kernel-defined source45 coefficient rows, and the
larger diagnostic relation space distinct.  A sampled rank is not closure.
"""
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,matrix,vector
from certificate_811_integrated_augmented_source_relations import origin,atomic_save

OUT=ROOT/'out/holonomic_source/parallel_811'
RAW_SHA='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'
RECIPE_SHA='05a04120ebcb78c633c46d2b97505586e7141f0471e5e6a0789979d0f91d1227'


def main():
    started=time.perf_counter();rawpath=ROOT/'out/qholo/8_11_ahat.json'
    recipepath=OUT/'actual_verified_source45_literal_recipe.json'
    extra=OUT/'actual_integrated_raw_target_extra8_n2_at_2.sobj'
    oldpath=OUT/'actual_integrated_raw_row_collection_n2_rows8_at_2.sobj'
    relationpath=OUT/'actual_lower_qbinomial_color_first8_char0.sobj'
    sourcepath=OUT/'actual_integrated_augmented_color1319_n2.sobj'
    if origin(rawpath)['sha256']!=RAW_SHA or origin(recipepath)['sha256']!=RECIPE_SHA:
        raise ValueError('unchanged raw/kernel source45 pins differ')
    recipe=json.loads(recipepath.read_text());old,new,relations,source=[load(str(p)) for p in [oldpath,extra,relationpath,sourcepath]]
    if new['current_color']!=2 or new['target_base_colors']!=list(range(10,18)) or old['target_base_colors']!=list(range(2,10)):
        raise ValueError('completed raw16 durable row layout differs')
    F=GF(1000003);v=F(4);N=v**2;actual=source['actual_old1319']
    def fraction(record):
        def poly(terms):return sum((F(a)/F(b)*v**e[0]*N**e[1] for e,a,b in terms),F(0))
        den=poly(record['denominator'])
        if not den:raise ArithmeticError('kernel45 actual coefficient guard fails')
        return poly(record['numerator'])/den
    catalog=[fraction(r) for r in recipe['literal_fraction_catalog2']]
    G=matrix(F,45,1319)
    for r in recipe['rows45']:
        for column,index in r['entries']:G[r['row'],column]=catalog[index]
    if any(G*actual):raise ArithmeticError('portable proved45 literal rows differ from actual finite source')
    keep=list(G.transpose().pivots());B=G.matrix_from_rows(keep);cols=list(B.pivots());inv=B.matrix_from_columns(cols).inverse()
    U=matrix(F,[old['rows'][i] for i in range(2,10)]+[new['rows'][i] for i in range(10,18)])
    if U!=new['unchanged_raw_target_rows16'] or any(U*actual):
        raise ArithmeticError('original raw16 source/readback differs')
    weights=matrix(F,[vector(F,[r[j] for j in cols])*inv for r in U.rows()]);P45=U-weights*B
    B384=relations['joined_relation_basis'];cols384=relations['pivot_columns'];inv384=relations['pivot_inverse']
    w384=matrix(F,[vector(F,[r[j] for j in cols384])*inv384 for r in U.rows()]);P384=U-w384*B384
    if P384!=new['projected_raw_target_rows16']:raise ArithmeticError('completed pilot384 projection differs')
    def profile(A):
        offsets=[0,1068,1242,1297,1308,1319]
        return dict(prefix_ranks=[int(A[:j,:].rank()) for j in range(1,17)],
            row_nonzero=[sum(bool(x) for x in r) for r in A.rows()],
            row_block_nonzero=[[sum(bool(x) for x in r[offsets[b]:offsets[b+1]]) for b in range(5)] for r in A.rows()],
            source_contractions_zero=not any(A*actual))
    report=dict(status='completed_unchanged_raw16_kernel45_vs_pilot384_fiber_profile',
        field=dict(prime=1000003,v=4,n=2),target_base_colors=list(range(2,18)),
        kernel_source_rows45=45,kernel_source_row_rank_at_fiber=int(B.nrows()),
        kernel_source_provenance=recipe['kernel_source_theorem'],kernel_source_commit=recipe['kernel_source_commit'],
        pilot_source_relation_rank=384,original_raw16=profile(U),modulo_kernel_proved45=profile(P45),
        modulo_diagnostic384=profile(P384),original_source_blocks=[1068,174,55,11,11],
        original45_not_384_is_the_current_kernel_source_relation_basis=True,
        actual_finite_field_source_and_row_arithmetic_only=True,raw_operator_sha256=RAW_SHA,
        raw_integer_rows=457100,raw_target_divided=False,characteristic_zero=False,
        generic_target_invariant_family_proved=False,all_index_initial_and_singular_obligations_closed=False,
        ann_all_proved=False,source_artifacts=[origin(p) for p in [recipepath,oldpath,extra,relationpath,sourcepath]],
        seconds=time.perf_counter()-started)
    destination=OUT/'actual_raw16_kernel45_vs_pilot384_n2.sobj'
    atomic_save(destination,dict(original_raw16=U,kernel_source_rows45=G,kernel_independent_rows=keep,
        kernel_basis=B,kernel_pivot_columns=cols,kernel_pivot_inverse=inv,kernel_relation_weights=weights,
        projected_modulo_kernel45=P45,projected_modulo_pilot384=P384,report=report))
    report['artifact']=origin(destination);report['atomic_literal_readback']=True
    jp=destination.with_suffix('.json')
    if jp.exists():raise ValueError('preserve completed raw16 kernel/pilot rank discrimination')
    jp.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
