"""Assemble the complete genuine 1319-state n2 color transition.

The state consists of actual third moments, the true k3=0 source, born3
remaining-index moments, and its two actual point faces. All inputs are
read back against immutable coefficient shards and genuine n2/n3 sources.
This finite-field diagnostic is not an all-index annihilation proof.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,save,matrix,vector
from certificate_811_local import OUT


def main():
    start=time.perf_counter();F=GF(1000003);v=F(4)
    paths=[OUT/'actual_integrated_final_color_moment_full_zero_future_n2.sobj',
        OUT/'actual_integrated_third_color_n2.sobj',OUT/'actual_integrated_third_source_only_n3.sobj',
        OUT/'actual_integrated_birth_strata.sobj',OUT/'actual_integrated_born3_final_color_pilot_0_55_forcing_0_64_n2.sobj']
    third,color,newsource,births,borncolor=[load(str(p)) for p in paths]
    if not third['report']['all_current_third_moment_color_rows_replayed']:raise ArithmeticError('actual third moment batch is incomplete')
    manifestpath=OUT/'actual_integrated_final_color_moment_full_zero_future_n2_shards/manifest.json';manifest=json.loads(manifestpath.read_text())
    if manifest['completed_rows']!=1068:raise ArithmeticError('actual original color manifest is incomplete')
    offsets=dict(third_moments=0,actual_k3_lower174=1068,born3_moments55=1242,born3_lower11=1297,born3_terminal11=1308)
    dim=1319;entries={};forcings={};inputs=[]
    def add(row,offset,coeff):
        for j,a in enumerate(coeff):
            if a:entries[(row,offset+j)]=entries.get((row,offset+j),F(0))+F(a)
    for k in range(0,1068,64):
        count=min(64,1068-k)
        stem='actual_integrated_born3_final_color_pilot_0_'+('55' if k==0 else '0')+'_forcing_'+str(k)+'_'+str(count)+'_n2'
        p=OUT/(stem+'.sobj');j=OUT/(stem+'.json');report=json.loads(j.read_text())
        if not report.get('atomic_literal_readback') or hashlib.sha256(p.read_bytes()).hexdigest()!=report['coefficient_artifact']['sha256']:
            raise ArithmeticError('original born3 forcing artifact bytes/readback differ')
        payload=load(str(p));records=payload['forcing_records']
        if len(records)!=count or [r['third_color_row'] for r in records]!=list(range(k,k+count)):
            raise ArithmeticError('actual born3 forcing has a missing/duplicate original moment row')
        for r in records:forcings[r['third_color_row']]=r
        inputs.append(report['coefficient_artifact']);del payload
    completed=0;third_born_replays=0
    for shard in manifest['shards']:
        p=Path(shard['path'])
        if hashlib.sha256(p.read_bytes()).hexdigest()!=shard['sha256']:raise ArithmeticError('original third literal coefficient shard changed')
        payload=load(str(p))
        if payload['start_row']!=completed or len(payload['records'])!=shard['row_count']:raise ArithmeticError('actual third shard coordinate range differs')
        for r in payload['records']:
            row=completed;completed+=1;b=forcings[row]
            if F(b['actual_value'])!=F(r['actual_old_born3_total']):raise ArithmeticError('actual forcing row source contraction differs')
            add(row,offsets['third_moments'],r['old_compressed_moment_coefficients'])
            add(row,offsets['actual_k3_lower174'],r['original_lower174_row'])
            add(row,offsets['born3_moments55'],b['coefficients'])
            add(row,offsets['born3_lower11'],b['lower11_row'])
            add(row,offsets['born3_terminal11'],b['terminal11_row']);third_born_replays+=1
        inputs.append(dict(path=str(p),sha256=shard['sha256']));del payload
    if completed!=1068:raise ArithmeticError('complete actual third state has an omitted row')
    C=color['coupled_color_transport174']
    def at(f,z):
        den=f.denominator()(z)
        if not den:raise ArithmeticError('actual lower source/color original rational guard fails')
        return F(f.numerator()(z))/den
    C0=C.apply_map(lambda f:at(f,F(1))).change_ring(F)
    for i in range(174):add(offsets['actual_k3_lower174']+i,offsets['actual_k3_lower174'],C0.row(i))
    if len(borncolor['color_records'])!=55:raise ArithmeticError('actual born3 color chart is incomplete')
    for r in borncolor['color_records']:
        row=offsets['born3_moments55']+11*r['shape']+r['coordinate']
        add(row,offsets['born3_moments55'],r['coefficients'])
        add(row,offsets['born3_lower11'],r['lower11_row'])
        add(row,offsets['born3_terminal11'],r['terminal11_row'])
    birthC0=borncolor['C'].apply_map(lambda f:at(f,F(1))).change_ring(F);D=borncolor['D']
    for i in range(11):
        add(offsets['born3_lower11']+i,offsets['born3_lower11'],birthC0.row(i))
        add(offsets['born3_terminal11']+i,offsets['born3_terminal11'],D.row(i))
    M=matrix(F,dim,dim,entries,sparse=True)
    old44={r['k3']:r['state174'] for r in color['actual_old_states']};new44={r['k3']:r['state174'] for r in newsource['actual_states']}
    born=next(s for s in births['strata'] if set(s['born_axes'])=={2});selection=[0,1,2,4,5,6,7,8,10,11,15]
    bornstates={n:{r['indices'][1]:vector(F,[r['state'][i] for i in selection]) for r in born['actual_source_states'] if r['n']==n} for n in [2,3]}
    old=vector(F,list(third['old_compressed_moments'])+list(old44[0])+list(borncolor['old_moments'])+list(bornstates[2][0])+list(bornstates[2][2]))
    new=vector(F,list(third['new_compressed_moments'])+list(new44[0])+list(borncolor['new_moments'])+list(bornstates[3][0])+list(bornstates[3][3]))
    if len(old)!=dim or len(new)!=dim:raise ArithmeticError('source-defined augmented coordinate count differs')
    predicted=M*old
    if predicted!=new:raise ArithmeticError('complete actual augmented finite color transition fails')
    rawpath=ROOT/'out/qholo/8_11_ahat.json';rawsha=hashlib.sha256(rawpath.read_bytes()).hexdigest()
    if rawsha!='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41':raise ArithmeticError('fixed raw operator changed')
    report=dict(status='complete_actual_augmented_finite_color_transition_replayed',n=2,next_n=3,v=4,prime=1000003,
        dimension=dim,coordinate_offsets=offsets,matrix_nonzero=len([a for a in entries.values() if a]),
        actual_third_moment_rows=1068,actual_born3_forcing_rows=third_born_replays,actual_born3_color_moment_rows=55,
        actual_lower174_color_rows=174,actual_born3_lower_color_rows=11,actual_born3_diagonal_terminal_color_rows=11,
        exact_actual_augmented_coordinate_replays=dim,all_lower_upper_birth_and_child_terms_retained=True,
        physical_readout_coordinate=0,actual_old_physical_readout=int(old[0]),actual_new_physical_readout=int(new[0]),
        raw_operator_rows=457100,raw_operator_sha256=rawsha,
        characteristic_zero_born3_color55_coefficient_identities_complete=True,characteristic_zero_complete_augmented_color=False,
        all_index_kernel_transport_instantiated=False,stable_fixed_raw_target_submodule_checked=False,ann_all_proved=False,
        source_artifacts=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths],
        original_coefficient_artifacts=inputs,seconds=time.perf_counter()-start)
    stem='actual_integrated_augmented_color1319_n2';output=OUT/(stem+'.sobj');temporary=OUT/(stem+'_writing.sobj')
    payload=dict(report=report,color1319=M,actual_old1319=old,actual_new1319=new,
        source_initial_recipe='At n=0 every moment is its literal weight at index1 times the corresponding actual singleton source; both born3 endpoint states equal its actual eleven-source singleton.')
    save(payload,str(temporary))
    if load(str(temporary))!=payload:raise ArithmeticError('atomic complete augmented literal save/load readback fails')
    temporary.replace(output);report.update(atomic_literal_readback=True,coefficient_artifact=dict(path=str(output),sha256=hashlib.sha256(output.read_bytes()).hexdigest(),bytes=output.stat().st_size))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['source_artifacts','original_coefficient_artifacts']}),flush=True)


if __name__=='__main__':main()
