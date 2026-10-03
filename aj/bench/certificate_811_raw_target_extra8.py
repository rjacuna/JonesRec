"""Extra eight genuine rolling raw-target rows, one color per guarded child.

Reuse the frozen completed base2..9 collection unchanged.  Only base10..17
is new.  Each invocation transports at most8 rows through one actual color
fiber, retaining all five source blocks and atomic source/flux recipes.
"""
import argparse
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,matrix,vector
from certificate_811_integrated_augmented_pullback import OriginalData,ActualFiber
from certificate_811_integrated_augmented_source_relations import atomic_save,origin

OUT=ROOT/'out/holonomic_source/parallel_811'
RAW_SHA='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'
OLD8_SHA='15a2f90ca4e07f5c948f1266a5275fa58ce8307a2de28d8c0e88f34ec5472e8d'
REL384_SHA='02beeb9a6598a9e168812a4580f4ce3fbb1143c6abb5dae0d03a74df4c151496'
PHI_SHA='31f8d670ea48243a8a8a8715a00ed9d8fd6b2208f84de9d1e55953a9400a3201'
BASES=list(range(10,18))
STEM='actual_integrated_raw_target_extra8_n2'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--resume',action='store_true')
    args=ap.parse_args();started=time.perf_counter();F=GF(1000003);prime=1000003;v=4
    rawpath=ROOT/'out/qholo/8_11_ahat.json'
    oldpath=OUT/'actual_integrated_raw_row_collection_n2_rows8_at_2.sobj'
    relationpath=OUT/'actual_lower_qbinomial_color_first8_char0.sobj'
    phipath=OUT/'actual_integrated_augmented_color1319_n2.sobj'
    pins=[origin(p) for p in [rawpath,oldpath,relationpath,phipath]]
    if [p['sha256'] for p in pins]!=[RAW_SHA,OLD8_SHA,REL384_SHA,PHI_SHA]:
        raise ValueError('immutable raw/source/completed8 origins differ')
    manifestpath=OUT/(STEM+'_latest.json')
    if args.resume:
        if not manifestpath.exists():raise ValueError('no durable extra8 prefix to resume')
        oldreport=json.loads(manifestpath.read_text());p=Path(oldreport['artifact']['path'])
        if origin(p)!=oldreport['artifact']:
            raise ArithmeticError('durable extra8 shard fingerprint differs')
        previous=load(str(p))
        if previous['raw_operator_sha256']!=RAW_SHA or previous['target_base_colors']!=BASES or previous['frozen_origins']!=pins:
            raise ArithmeticError('durable extra8 literal provenance differs')
        current=int(previous['current_color']);rows=previous['rows'];weights=previous['raw_weights']
        native=previous['native_targets'];shards=previous['completed_previous_shards']+[oldreport['artifact']]
        if current==2:
            print(json.dumps(dict(status='extra8_raw_orbit_already_complete',artifact=oldreport['artifact'],
                                  completed_rows16=True,ann_all_proved=False)),flush=True);return
    else:
        if manifestpath.exists():raise ValueError('preserve durable extra8 prefix with --resume')
        literal=json.loads(rawpath.read_text())['coefficients']
        if len(literal)!=457100 or max(r[0] for r in literal)!=13:
            raise ArithmeticError('original raw457100 row payload/order differs')
        vp={};np={base:{} for base in BASES};NN={base:pow(v,base,prime) for base in BASES}
        sums={base:[0]*14 for base in BASES}
        for d,j,e,c in literal:
            if e not in vp:vp[e]=pow(v,-2*e,prime)
            a=c*vp[e]
            for base in BASES:
                if j not in np[base]:np[base][j]=pow(NN[base],-2*j,prime)
                sums[base][d]=(sums[base][d]+a*np[base][j])%prime
        weights={base:vector(F,values) for base,values in sums.items()}
        current=30;rows={17:vector(F,1319)};rows[17][0]=weights[17][13]
        native={};shards=[]
        del literal,vp,np,sums
    data=OriginalData()
    if args.resume and data.fingerprints!=previous['original_source_artifacts']:
        raise ArithmeticError('original actual source/color coefficient origins changed')
    n=current-1;fiber=ActualFiber(data,n);outgoing={};recipes={}
    print(json.dumps(dict(stage='actual_color_fiber_loaded',color=n,active_rows=len(rows),
                          seconds=time.perf_counter()-started)),flush=True)
    independent=load(str(phipath)) if n==2 else None
    for base,incoming in sorted(rows.items()):
        result,recipe=fiber.pullback(incoming)
        if n==2 and result!=incoming*independent['color1319']:
            raise ArithmeticError('extra8 final pullback differs from complete original Phi2')
        if n>=base:result[0]+=weights[base][n-base]
        if n==base:native[base]=result
        outgoing[base]=result;recipes[base]=recipe
    for base in BASES:
        if n==base+13 and base not in outgoing:
            outgoing[base]=vector(F,1319);outgoing[base][0]=weights[base][13]
    if not 1<=len(outgoing)<=8:
        raise ArithmeticError('extra8 child exceeded bounded target row count')
    complete=n==2
    report=dict(status='unchanged_raw16_collection_complete' if complete else 'unchanged_raw_extra8_atomic_color_step',
        field=dict(prime=1000003,v=4,current_color=n),old_completed_target_base_colors=list(range(2,10)),
        new_target_base_colors=BASES,new_active_rows=len(outgoing),remaining_color_steps=n-2,
        original_source_blocks=[1068,174,55,11,11],all_original_faces_born3_box_born23_and_true_child_retained=True,
        original_completed_raw8_reused_without_recomputation=True,one_actual_color_fiber_per_guarded_child=True,
        at_most8_functionals_per_child=True,raw_operator_sha256=RAW_SHA,raw_operator_integer_rows=457100,
        raw_target_divided=False,characteristic_zero=False,generic_target_orbit_stability_proved=False,
        source_defined_initial_zero_obligations_complete=False,ann_all_proved=False,
        frozen_origins=pins,completed_previous_shards=shards,seconds=time.perf_counter()-started)
    payload=dict(target_base_colors=BASES,current_color=n,rows=outgoing,native_targets=native,raw_weights=weights,
        raw_operator_sha256=RAW_SHA,frozen_origins=pins,original_source_artifacts=data.fingerprints,
        completed_previous_shards=shards,last_step_actual_source_and_flux_recipes=recipes,report=report)
    if complete:
        original=load(str(oldpath));relation=load(str(relationpath))
        if original['target_base_colors']!=list(range(2,10)) or original['current_color']!=2:
            raise ArithmeticError('unchanged completed raw8 layout differs')
        U=matrix(F,[original['rows'][i] for i in range(2,10)]+[outgoing[i] for i in BASES])
        actual=independent['actual_old1319']
        if any(U*actual):raise ArithmeticError('true raw16 functionals fail independently defined actual source2')
        B=relation['joined_relation_basis'];columns=relation['pivot_columns'];inverse=relation['pivot_inverse']
        relation_weights=matrix(F,[vector(F,[r[j] for j in columns])*inverse for r in U.rows()])
        projected=U-relation_weights*B
        if projected[:8,:]!=relation['unchanged_raw_target_projection']:
            raise ArithmeticError('new collection modified old8 fixed raw row projections')
        ranks=[int(projected[:j,:].rank()) for j in range(1,17)]
        report.update(completed_raw_target_rows=16,genuine_source_relation_rank=384,
            original_raw16_rank=int(U.rank()),projected_raw_target_prefix_ranks=ranks,
            projected_raw_target_row_nonzero=[sum(bool(a) for a in r) for r in projected.rows()],
            first_observed_rank_plateau=(next((j for j in range(1,16) if ranks[j]==ranks[j-1]),None)),
            finite_field_plateau_not_generic_orbit_certificate=True,all_original_actual_source_contractions_zero=True)
        payload.update(unchanged_raw_target_rows16=U,projected_raw_target_rows16=projected,
                       genuine_source_relation_weights=relation_weights)
    destination=OUT/(STEM+'_at_'+str(n)+'.sobj')
    atomic_save(destination,payload)
    report.update(artifact=origin(destination),atomic_literal_readback=True)
    temporary=manifestpath.with_name(manifestpath.stem+'_writing.json')
    temporary.write_text(json.dumps(report,indent=2)+'\n');temporary.replace(manifestpath)
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
