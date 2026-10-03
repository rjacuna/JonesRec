"""Portable literal coefficients for the independently proved source45 rows."""
import hashlib
import json
import re
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'


def origin(p,pin=None):
    raw=p.read_bytes();digest=hashlib.sha256(raw).hexdigest()
    if pin is not None and digest!=pin:raise ValueError('immutable verified source45 coefficient source differs')
    return dict(path=str(p),sha256=digest,bytes=len(raw))


def main():
    kp=ROOT/'lean/JonesRec/Holonomic/VerifiedSourceRelations811.lean'
    sp=ROOT/'lean/JonesRec/Holonomic/LowerSelectedSymmetry811.lean'
    gp=ROOT/'lean/JonesRec/Holonomic/TerminalFirstRecipes811.lean'
    pp=ROOT/'lean/JonesRec/Holonomic/SecondSourceTerminalSource811.lean'
    qp=OUT/'actual_lower_first_born3_lower_source_recipe.json'
    fp=OUT/'actual_integrated_terminal_two_first_cleared_recipe_char0.json'
    pins=[origin(p) for p in [kp,sp,gp,pp]]
    pins += [origin(qp,'2de4c54b330d5e8b5bf24204be598ee210b8161b73ab6fc512bbe2de800be1fe'),
             origin(fp,'0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4')]
    def vector_from_lean(path,name):
        match=re.search(r'def '+re.escape(name)+r'[^\n]*:= !\[([^\]]+)\]',path.read_text())
        if match is None:raise ValueError('literal kernel selector vector missing')
        return [int(x.strip()) for x in match.group(1).split(',')]
    left=vector_from_lean(sp,'leftCoordinate');right=vector_from_lean(sp,'rightCoordinate')
    kept=vector_from_lean(pp,'keptIncident')
    if kept!=[0,1,2,4,5,6,7,10] or len(left)!=14 or len(right)!=14:
        raise ValueError('proved original row selector ordering differs')
    text=gp.read_text()
    def gids(name):
        match=re.search(r'def '+name+r'[^\n]*:= !\[([^\]]+)\]',text)
        if match is None:raise ValueError('literal original G coefficient support missing')
        return [None if x.strip()=='none' else int(x.strip().removeprefix('some ')) for x in match.group(1).split(',')]
    gsupport=[gids('scalarConstraint2x8Ids0'),gids('scalarConstraint2x8Ids1')]
    source=json.loads(fp.read_text());qrow=json.loads(qp.read_text())
    unit=dict(numerator=[[[0,0],'1','1']],denominator=[[[0,0],'1','1']])
    minus=dict(numerator=[[[0,0],'-1','1']],denominator=[[[0,0],'1','1']])
    catalog=[unit,minus,qrow['zero_row_coefficient2']];gids_map={64:0}
    for gid in range(66,71):
        f=source['literal_fraction_catalog'][gid]
        if any(e[2] for kind in ['numerator','denominator'] for e,_,_ in f[kind]):
            raise ValueError('original G scalar unexpectedly depends on first index')
        gids_map[gid]=len(catalog)
        catalog.append({kind:[[e[:2],a,b] for e,a,b in f[kind]] for kind in ['numerator','denominator']})
    rows=[]
    for bank in range(6):
        for t in range(4):rows.append(dict(row=len(rows),family='proved_actual_lower_moment',
            entries=[[bank*174+150+t,0],[bank*174+158+t,2]]))
    for t in range(4):rows.append(dict(row=len(rows),family='proved_actual_lower_value',
        entries=[[1068+150+t,0],[1068+158+t,2]]))
    for a,b in zip(left,right):rows.append(dict(row=len(rows),family='proved_zero_primitive_lower_symmetry',
        entries=[[1068+a,0],[1068+b,1]]))
    rows.append(dict(row=42,family='proved_actual_born_lower_self_child',entries=[[1303,0],[1307,2]]))
    for r,ids in enumerate(gsupport):
        rows.append(dict(row=43+r,family='proved_actual_born_upper_constraint',
            entries=[[1308+kept[a],gids_map[gid]] for a,gid in enumerate(ids) if gid is not None]))
    if len(rows)!=45 or sum(len(r['entries']) for r in rows)!=94:
        raise ValueError('proved source45 literal row/support count differs')
    result=dict(schema='actual.verified.source45.literal.coefficient.recipe.v1',variables=['v','N'],sources=pins,
        kernel_source_commit='1933346',kernel_matrix='VerifiedSourceRelations811.relations45',
        kernel_source_theorem='VerifiedSourceRelations811.actual_source_relations45',
        actual_source='ActualMomentSource811.source1319(frame,future,n)',
        original_source_blocks=[1068,174,55,11,11],literal_fraction_catalog2=catalog,rows45=rows,
        original_G_specialization='literal fractions64,66..70 at X1=1; original G signs retained',
        source_zero_is_independently_kernel_proved=True,sampled_source_zero_not_used_as_definition=True,
        all_index_color_transport_certificate_complete=False,raw_target_modified=False,ann_all_proved=False)
    destination=OUT/'actual_verified_source45_literal_recipe.json'
    if destination.exists():
        if json.loads(destination.read_text())!=result:raise ValueError('preserve pinned source45 literal recipe')
    else:destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(origin(destination)),flush=True)


if __name__=='__main__':main()
