"""Bounded rolling collection of transported fixed raw-target functionals.

U_j(n)=Phi(n)...Phi(n+j-1)R(n+j) is the collection that can support actual
simultaneous induction if its next transported row closes modulo genuine
finite-source relations. This producer tests a small exact finite-field
fiber; it never substitutes a guessed recurrence or annihilation premise.
Each guarded child performs one color step for at most8 rows.
"""
import argparse, hashlib, json, sys, time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF, load, save, matrix, vector
from certificate_811_local import OUT
from certificate_811_integrated_augmented_pullback import OriginalData, ActualFiber

RAW_SHA='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'


def origin(p):
    return dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),bytes=p.stat().st_size)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--base',type=int,default=2);ap.add_argument('--rows',type=int,default=4)
    ap.add_argument('--resume',action='store_true')
    ap.add_argument('--publish-complete',action='store_true',help='read back an already saved final shard and publish its report')
    args=ap.parse_args();started=time.perf_counter()
    if args.base!=2 or not 1<=args.rows<=8: raise ValueError('actual checked chart2 supports a bounded1..8 raw-target collection')
    F=GF(1000003);prime=1000003;v=4;bases=list(range(args.base,args.base+args.rows))
    stem='actual_integrated_raw_row_collection_n2_rows'+str(args.rows);mp=OUT/(stem+'_latest.json')
    rawpath=ROOT/'out/qholo/8_11_ahat.json'
    if hashlib.sha256(rawpath.read_bytes()).hexdigest()!=RAW_SHA: raise ArithmeticError('immutable raw operator changed')
    if args.publish_complete:
        p=OUT/(stem+'_at_'+str(args.base)+'.sobj');payload=load(str(p))
        if payload['current_color']!=args.base or payload['target_base_colors']!=bases or payload['raw_operator_sha256']!=RAW_SHA:
            raise ArithmeticError('completed raw collection identity changed')
        U=matrix(F,[payload['rows'][base] for base in bases])
        actual=load(str(OUT/'actual_integrated_augmented_color1319_n2.sobj'))['actual_old1319']
        if any(U*actual):raise ArithmeticError('completed collection actual source readback fails')
        report=dict(payload['report']);rp=Path(report['relation_projection_artifact']['path'])
        if origin(rp)!=report['relation_projection_artifact']:raise ArithmeticError('completed relation projection origin changed')
        relations=load(str(rp));basis=relations['relation_matrix'].matrix_from_rows(relations['independent_relation_rows'])
        if U-payload['relation_weights']*basis!=payload['projected_rows']:
            raise ArithmeticError('completed literal relation projection readback fails')
        if payload['rows'][2]!=load(str(OUT/'actual_integrated_raw_target_horner_n2_at_2.sobj'))['row1319']:
            raise ArithmeticError('completed raw collection differs from prior unchanged Horner row')
        report.update(artifact=origin(p),atomic_literal_readback=True,completed_report_recovered_without_color_recomputation=True)
        mt=OUT/(stem+'_latest_writing.json');mt.write_text(json.dumps(report,indent=2,default=int)+'\n');mt.replace(mp)
        print(json.dumps(report,default=int),flush=True);return
    if args.resume:
        old=json.loads(mp.read_text());p=Path(old['artifact']['path'])
        if origin(p)!=old['artifact']: raise ArithmeticError('immutable row collection checkpoint changed')
        previous=load(str(p));rows=previous['rows'];weights=previous['raw_weights'];current=previous['current_color'];native=previous['native_targets']
        if previous['target_base_colors']!=bases or previous['raw_operator_sha256']!=RAW_SHA: raise ArithmeticError('raw collection origin changed')
        if current==args.base:
            print(json.dumps(dict(status='raw_target_collection_already_complete',artifact=old['artifact'],ann_all_proved=False)),flush=True);return
    else:
        if mp.exists(): raise ValueError('preserve atomic collection with --resume')
        literal=json.loads(rawpath.read_text())['coefficients']
        if len(literal)!=457100 or max(r[0] for r in literal)!=13: raise ArithmeticError('fixed raw row count/order changed')
        weights={};vp={};np={base:{} for base in bases};NN={base:pow(v,base,prime) for base in bases}
        sums={base:[0]*14 for base in bases}
        for d,j,e,c in literal:
            if e not in vp:vp[e]=pow(v,-2*e,prime)
            a=c*vp[e]
            for base in bases:
                if j not in np[base]:np[base][j]=pow(NN[base],-2*j,prime)
                sums[base][d]=(sums[base][d]+a*np[base][j])%prime
        weights={base:vector(F,x) for base,x in sums.items()};current=max(bases)+13;rows={};native={}
        rows[max(bases)]=vector(F,1319);rows[max(bases)][0]=weights[max(bases)][13]
        del literal,vp,np,sums
    data=OriginalData()
    if args.resume and previous['original_source_artifacts']!=data.fingerprints: raise ArithmeticError('actual source coefficient origin changed')
    n=current-1;fiber=ActualFiber(data,n);newrows={};recipes={};independent=None
    if n==2: independent=load(str(OUT/'actual_integrated_augmented_color1319_n2.sobj'))
    for base,row in rows.items():
        outgoing,recipe=fiber.pullback(row)
        if n==2 and outgoing!=row*independent['color1319']: raise ArithmeticError('raw collection pullback differs from independent actual1319 matrix')
        if n>=base:outgoing[0]+=weights[base][n-base]
        if n==base:
            native[base]=outgoing
            if base==3:
                source=load(str(OUT/'actual_integrated_augmented_color1319_n2.sobj'))['actual_new1319']
                if outgoing.dot_product(source): raise ArithmeticError('native raw target3 fails the independently defined actual source')
        newrows[base]=outgoing;recipes[base]=recipe
    for base in bases:
        if n==base+13 and base not in newrows:
            newrows[base]=vector(F,1319);newrows[base][0]=weights[base][13]
    current=n;complete=current==args.base
    report=dict(status='fixed_raw_target_row_collection_complete' if complete else 'fixed_raw_target_row_collection_atomic_step',
        target_base_colors=bases,current_color=current,active_target_rows=len(newrows),remaining_color_steps=current-args.base,
        raw_integer_rows=457100,raw_offset_order=13,raw_operator_sha256=RAW_SHA,
        source_blocks=[1068,174,55,11,11],formula='U_j(n)=Phi(n)...Phi(n+j-1)R(n+j)',
        one_original_color_fiber_per_child=True,all_original_face_and_born_terms_retained=True,
        characteristic_zero=False,stable_target_collection_proved=False,
        actual_generic_initial_and_singular_index_obligations_complete=False,ann_all_proved=False,
        seconds=time.perf_counter()-started)
    if complete:
        previous_raw=load(str(OUT/'actual_integrated_raw_target_horner_n2_at_2.sobj'))['row1319']
        if newrows[2]!=previous_raw: raise ArithmeticError('unchanged raw base2 Horner representative changed')
        U=matrix(F,[newrows[base] for base in bases]);actual=independent['actual_old1319']
        if any(U*actual): raise ArithmeticError('transported raw collection fails the actual source2 contraction')
        rp=OUT/'actual_integrated_augmented_source_relation_projection_born_faces_first_terminal_n2.sobj'
        if not rp.exists():rp=OUT/'actual_integrated_augmented_source_relation_projection_born_faces_n2.sobj'
        if not rp.exists():rp=OUT/'actual_integrated_augmented_source_relation_projection_born_n2.sobj'
        if not rp.exists():rp=OUT/'actual_integrated_augmented_source_relation_projection_n2.sobj'
        relations=load(str(rp));columns=relations['pivot_columns'];inverse=relations['pivot_inverse'];basis=relations['relation_matrix'].matrix_from_rows(relations['independent_relation_rows'])
        projected=[];relation_weights=[]
        for row in U.rows():
            w=vector(F,[row[j] for j in columns])*inverse;projected.append(row-w*basis);relation_weights.append(w)
        projected=matrix(F,projected)
        ranks=[int(projected.matrix_from_rows(list(range(i))).rank()) for i in range(1,args.rows+1)]
        report.update(original_collection_rank=int(U.rank()),genuine_source_relation_rank=int(basis.nrows()),
            projected_prefix_ranks=ranks,small_closed_collection_candidate_dimension=(next((i for i in range(1,args.rows) if all(r==ranks[i-1] for r in ranks[i:])),None)),
            projected_row_nonzero=[sum(bool(a) for a in row) for row in projected.rows()],
            all_actual_source2_contractions_zero=True,relation_projection_artifact=origin(rp))
        report['finite_field_rank_plateau_does_not_prove_generic_stability']=True
    payload=dict(target_base_colors=bases,current_color=current,rows=newrows,native_targets=native,raw_weights=weights,
        raw_operator_sha256=RAW_SHA,original_source_artifacts=data.fingerprints,last_step_recipes=recipes,report=report)
    if complete:payload.update(projected_rows=projected,relation_weights=matrix(F,relation_weights))
    p=OUT/(stem+'_at_'+str(current)+'.sobj');tmp=OUT/(stem+'_writing.sobj')
    if p.exists():raise ValueError('immutable raw collection color checkpoint already exists')
    save(payload,str(tmp))
    if load(str(tmp))!=payload:raise ArithmeticError('raw collection atomic literal readback fails')
    tmp.replace(p);report.update(artifact=origin(p),atomic_literal_readback=True)
    mt=OUT/(stem+'_latest_writing.json');mt.write_text(json.dumps(report,indent=2)+'\n');mt.replace(mp)
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
