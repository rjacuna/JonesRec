"""Refresh the artifact checkpoint without treating producer checks as proofs."""
import hashlib,json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
DEST=ROOT/'aj/bench/fixtures/8_11_target_closure_symbolic_sources_checkpoint.json'
DIMS={'zero':104,'frame':12,'linear':87,'constant_regular_terminal':12}


def artifact(path):
    raw=path.read_bytes()
    return dict(path=str(path.relative_to(ROOT)),sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw))


def checked_artifact(path):
    report=json.loads(path.with_suffix('.json').read_text())
    result=artifact(path)
    saved=report.get('artifact')
    if saved and (saved['sha256']!=result['sha256'] or saved['bytes']!=result['bytes']):
        raise ArithmeticError('checkpoint artifact changed: '+str(path))
    return result,report


def main():
    data=json.loads(DEST.read_text());shards=[]
    for chart,count in DIMS.items():
        selected=[]
        for path in OUT.glob('actual_raw9_symbolic_source_'+chart+'_*_char0.sobj'):
            item,report=checked_artifact(path)
            if not report['coefficient_identities_characteristic_zero'] or not report['both_actual_faces_and_born_box_retained']:
                raise ArithmeticError('incomplete literal source replay')
            selected.append(dict(chart=chart,start=report['start'],count=report['count'],artifact=item))
        end=0
        for entry in sorted(selected,key=lambda e:e['start']):
            if entry['start']!=end:raise ArithmeticError('source shard gap or overlap')
            end+=entry['count'];shards.append(entry)
        if end!=count:raise ArithmeticError('source family is incomplete')
    physical=[]
    for offset in range(1,23):
        suffix='' if offset==1 else '_offset'+str(offset)
        item,report=checked_artifact(OUT/('actual_raw9_physical_pullback_symbolic_N_v4'+suffix+'.sobj'))
        if report['original_fiber_coordinate_checks']!=1319 or report.get('physical_offset',1)!=offset:
            raise ArithmeticError('physical readout replay missing')
        physical.append(dict(offset=offset,artifact=item))
    raw_targets=[]
    for offset in range(10):
        item,report=checked_artifact(OUT/('actual_raw9_raw_target_symbolic_N_v4_offset'+str(offset)+'.sobj'))
        if report['literal_raw_rows']!=457100 or report['raw_content_divided'] or report['raw_operator_sha256']!=data['raw_operator_sha256']:
            raise ArithmeticError('raw target provenance changed')
        raw_targets.append(dict(offset=offset,artifact=item))
    probe=OUT/'actual_raw9_fresh_color_closure_probe_16_17_19.sobj'
    probe_artifact,report=checked_artifact(probe)
    if any(e['first_nine_rank']!=9 or e['first_ten_rank']!=9 or e['raw_identity_coordinate_checks']!=1319 for e in report['specializations']):
        raise ArithmeticError('fresh closure probe failed')
    projection,project_report=checked_artifact(OUT/'actual_raw9_source_free_target_projection.sobj')
    if project_report['source_free_coordinates']!=423 or not project_report['raw_scalar_contents_restored']:
        raise ArithmeticError('symbolic modular projection is incomplete')
    residuals=[]
    for offset in [7,8,9]:
        item,residual_report=checked_artifact(OUT/('actual_raw9_source_projected_target_residual_offset'+str(offset)+'.sobj'))
        if residual_report['coordinate_count']!=1319 or residual_report['source_free_coordinates_checked']!=423:
            raise ArithmeticError('full raw residual replay missing')
        residuals.append(dict(offset=offset,artifact=item))
    sparse=[]
    rational_sparse=[]
    for prefix,destination,field in [
        ('actual_raw9_source_sparse_elimination_step',sparse,'GF(1000003)(N)'),
        ('actual_raw9_source_sparse_char0_step',rational_sparse,'QQ(v,N)')]:
        for path in OUT.glob(prefix+'*.sobj'):
            item,sparse_report=checked_artifact(path)
            if sparse_report['coefficient_field']!=field or sparse_report['full_inverse_formed']:
                raise ArithmeticError('incorrect sparse elimination field or representation')
            if not 0<=sparse_report['start']<sparse_report['end']<=239:
                raise ArithmeticError('invalid sparse checkpoint range')
            destination.append(dict(start=sparse_report['start'],end=sparse_report['end'],artifact=item,
                remaining_nonzero=sparse_report['remaining_nonzero']))
        destination.sort(key=lambda e:e['end'])
        previous=0
        for entry in destination:
            if entry['start']!=previous:raise ArithmeticError('sparse elimination checkpoint gap or overlap')
            previous=entry['end']
    data.update(source_row_shards=shards,completed_third_source_rows=sum(DIMS.values()),
        complete_external_source_rows=242,physical_readouts=physical,raw_target_readouts=raw_targets,
        fresh_closure_probes=dict(artifact=probe_artifact,specializations=report['specializations'],
            symbolic_N_closure_proved=False,characteristic_zero=False),
        denominator_inventory=artifact(OUT/'actual_raw9_complete_source_denominator_inventory.json'),
        source_projection_minor=artifact(OUT/'actual_raw9_symbolic_source_projection_minor_char0.sobj'),
        symbolic_modular_free_projection=projection,full_raw_residuals=residuals,
        symbolic_modular_sparse_elimination=sparse,characteristic_zero_sparse_elimination=rational_sparse)
    DEST.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(dict(source_rows=242,physical_offsets=len(physical),raw_target_offsets=len(raw_targets),
        fresh_specializations=len(report['specializations']),ann_all_proved=False)))


if __name__=='__main__':main()
