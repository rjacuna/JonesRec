"""Independent integer parsing of selected-M kernel literals and 1408 slots."""
import ast
import argparse
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path
from certificate_811_physical_second_local_readback import parse,times,plus,scale,ONE

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
PIN='85db4155824d7ae1335c46bd19938e24ecc5598a3bccd3eb2ac3f37621bb9d58'


def read(source):
    values={};variables={n:{tuple(int(i==j) for i in range(4)):Fraction(1)} for j,n in enumerate(['v','N','Y','Z'])}
    def walk(n):
        if isinstance(n,ast.Constant) and type(n.value) is int:return scale(ONE,n.value)
        if isinstance(n,ast.Name) and n.id in variables:return variables[n.id]
        if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):return scale(walk(n.operand),-1)
        if isinstance(n,ast.BinOp):
            if isinstance(n.op,ast.Add):return plus(walk(n.left),walk(n.right))
            if isinstance(n.op,ast.Sub):return plus(walk(n.left),scale(walk(n.right),-1))
            if isinstance(n.op,ast.Mult):return times(walk(n.left),walk(n.right))
            if isinstance(n.op,ast.Pow) and isinstance(n.right,ast.Constant) and type(n.right.value) is int and n.right.value>=0:
                a=ONE
                for _ in range(n.right.value):a=times(a,walk(n.left))
                return a
        raise ValueError('unsupported selected-M integer literal')
    pattern=r'^def ((?:numerator|denominator|rawNumerator|rawDenominator|quotient|atom)\d+) \(v N Y Z : K\) : K := ([^\n]+)$'
    for name,raw in re.findall(pattern,source,re.M):
        if name in values:raise ValueError('duplicate selected-M integer literal')
        values[name]=walk(ast.parse(re.sub(r':\s*(?:K|ℕ)','',raw).replace('^','**'),mode='eval').body)
    return values


def replay(source,data,catalog):
    values=read(source);fids=sorted({r['original_M_fraction_id'] for r in data['selected_M86']});fmap={i:j for j,i in enumerate(fids)}
    for i,f in enumerate(fids):
        raw=catalog['literal_coefficient_catalog'][f]['literal_flat_fraction']
        for part in ['numerator','denominator']:
            if values.get(part+str(i))!=parse(raw[part]):raise ValueError('original selected-M literal polynomial differs')
    named=[];keys=set()
    for r in data['selected_M86']:
        q=r['actual_matrix_recipe'];key=(r['original_M_fraction_id'],q['kind'],q.get('literal_pair_id'),q.get('literal_scalar_id'),q.get('node_upper_entry'))
        if key in keys:continue
        keys.add(key);named.append(r)
    for i,r in enumerate(named):
        raw=r['exact_named_product_fraction'];j=fmap[r['original_M_fraction_id']]
        rn,rd=values.get('rawNumerator'+str(i)),values.get('rawDenominator'+str(i));q=values.get('quotient'+str(i))
        if (rn,rd)!=(parse(raw['numerator']),parse(raw['denominator'])):raise ValueError('raw named source product literal differs')
        if times(values['numerator'+str(j)],q)!=rn or times(values['denominator'+str(j)],q)!=rd:raise ValueError('kernel literal cancellation quotient differs')
        recipe=r['actual_matrix_recipe']
        if recipe['kind']=='original_remaining':expression=f'FirstK2RemainingRows811.originalValue v N Y Z {recipe["literal_pair_id"]}'
        else:
            it,jt=[(0,0),(0,1),(1,1)][recipe['node_upper_entry']]
            scalar=f'SecondSourceDirectBinding811.literalCoefficient v N Y {recipe["literal_scalar_id"]}' if recipe['kind']=='original_direct' else 'SecondSourceChild811.childScalar v N Y'
            expression=f'({scalar})*ThirdSourceIndex811.nodeFlat v N Z Y {it} {jt}'
        match=re.search(r'^def named'+str(i)+r' \(v N Y Z : K\) : K := (.+)$',source,re.M)
        if not match or match[1]!=expression:raise ValueError('original named M API pointer differs')
    expected={(r['row'],r['column']):fmap[r['original_M_fraction_id']] for r in data['selected_M86']}
    rows={}
    for row,raw in re.findall(r'^def rowIds(\d+) : Fin 44 → Option \(Fin 21\) := !\[([^\]]+)\]$',source,re.M):
        row=int(row)
        if row in rows:raise ValueError('duplicate original selected row')
        entries=raw.split(',')
        if len(entries)!=44:raise ValueError('selected-M literal row is not length44')
        rows[row]=[]
        for c,e in enumerate(entries):
            if e=='none':fid=None
            else:
                m=re.fullmatch(r'\(some (\d+)\)',e)
                if not m or not 0<=int(m[1])<21:raise ValueError('invalid selected-M literal fraction selector')
                fid=int(m[1])
            if fid!=expected.get((row,c)):raise ValueError('selected-M original sparse row pointer differs')
            rows[row].append(fid)
    if sorted(rows)!=data['supported_F_source_rows32']:raise ValueError('original supported source row selectors changed')
    if len(values)!=127:raise ValueError('incomplete selected-M integer literal inventory')
    return len(values)


def replay_wrappers(directory,data):
    named=[];keys=set();locations={}
    for r in data['selected_M86']:
        q=r['actual_matrix_recipe'];key=(r['original_M_fraction_id'],q['kind'],q.get('literal_pair_id'),q.get('literal_scalar_id'),q.get('node_upper_entry'))
        if key not in keys:keys.add(key);named.append(key)
        locations[r['row'],r['column']]=named.index(key)
    pins={}
    for row in data['supported_F_source_rows32']:
        path=directory/f'R{row:02d}.lean';source=path.read_text();group,tail=divmod(row,4)
        match=re.search(r'^def flatRow \(v N Y Z : K\) \(j : Fin 44\) : K := (.*?)\n\ntheorem',source,re.M|re.S)
        if not match:raise ValueError('actual source row expression missing')
        expression=' '.join(match[1].split())
        if group in [0,4]:expected=f'FirstK2RemainingRows811.originalRemaining v N Y Z {int(group==4)} {tail} j'
        elif group==10:expected=f'SecondSourceAssembly811.childRow v N Y Z {tail} (finProdFinEquiv.symm j)'
        else:
            incident={1:0,2:1,3:2,5:3,6:4,7:5,8:6,9:7}[group]
            expected=f'let jd : Fin 11 × Fin 4 := finProdFinEquiv.symm j if h : jd.1.val < 10 then SecondSourceDirectBinding811.originalIncidentMatrix v N Y {incident} ⟨jd.1.val,h⟩* SecondSourceDirectVolume811.tailNodeMatrix (ThirdSourceIndex811.nodeFlat v N Z Y) {tail} jd.2 else 0'
        if expression!=expected:raise ValueError('actual source group/tail selector changed')
        ids=list(map(int,re.findall(r'using binding(\d+) v N Y Z h',source)))
        if ids!=[locations[row,c] for c in range(44) if (row,c) in locations]:raise ValueError('selected row proof original named coefficient pointer differs')
        if f'row{row:02d} v (v^n) ((v^k2)^2) ((v^k3)^2) j=' not in source or f'serializedMatrix v n k2 k3 {row} j' not in source:
            raise ValueError('actual strict source matrix row target changed')
        if '(hk : k2<n)' not in source:raise ValueError('actual source row lost strict interior domain')
        pins[path.name]=hashlib.sha256(path.read_bytes()).hexdigest()
    assembly=directory/'Assembly.lean';source=assembly.read_text()
    rows=','.join(map(str,data['supported_F_source_rows32']))
    if f'def sourceRows32 : Fin 32 → Fin 44 := ![{rows}]' not in source:raise ValueError('aggregate supported source selectors changed')
    match=re.search(r'def selectedMatrix.*?\n  !\[([^\]]+)\]',source,re.S)
    expected=','.join(f'Data.row{r:02d} v N Y Z' for r in data['supported_F_source_rows32'])
    if not match or match[1]!=expected:raise ValueError('aggregate original selected M rows changed')
    pins[assembly.name]=hashlib.sha256(assembly.read_bytes()).hexdigest()
    return pins


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--require-kernel-complete',action='store_true');args=ap.parse_args()
    p=OUT/'actual_physical_e0_second_selected_M_actual_matrix_recipe.json';b=p.read_bytes()
    if hashlib.sha256(b).hexdigest()!=PIN:raise ValueError('original selected-M source pin changed')
    data=json.loads(b);cp=Path(data['sources']['catalog']['path']);cb=cp.read_bytes()
    if hashlib.sha256(cb).hexdigest()!=data['sources']['catalog']['sha256']:raise ValueError('original M catalog pin changed')
    catalog=json.loads(cb);lean=ROOT/'lean/JonesRec/Holonomic/PhysicalSecondSelectedM811/Data.lean';source=lean.read_text();count=replay(source,data,catalog)
    wrapper_pins=replay_wrappers(lean.parent,data)
    rejected=0
    for kind in ['coefficient','selector','named_api']:
        changed=source
        if kind=='coefficient':changed=re.sub(r'(def numerator0 \(v N Y Z : K\) : K := )([^\n]+)',r'\1(1 + \2)',source,count=1)
        elif kind=='selector':changed=source.replace('def rowIds02 : Fin 44 → Option (Fin 21) := ![none,','def rowIds02 : Fin 44 → Option (Fin 21) := ![(some 0),',1)
        else:changed=source.replace('FirstK2RemainingRows811.originalValue v N Y Z 17','FirstK2RemainingRows811.originalValue v N Y Z 18',1)
        if changed==source:raise ValueError('mutation failed to alter selected literal')
        try:replay(changed,data,catalog)
        except ValueError:rejected+=1
        else:raise ValueError('corrupted selected M literal accepted')
    kernel_complete=False
    if args.require_kernel_complete:
        checkpoint=OUT/'actual_physical_e0_second_selected_M_bounded_kernel_checks.json';checks=json.loads(checkpoint.read_text())
        checked=set()
        for entry in checks['entries']:
            if entry['returncode']!=0:raise ValueError('selected kernel row check failed')
            for name,pin in entry['common_source_pins'].items():
                if hashlib.sha256((lean.parent/(name+'.lean')).read_bytes()).hexdigest()!=pin:raise ValueError('kernel common dependency source pin differs')
            for name,pin in entry['source_pins'].items():
                if wrapper_pins[name+'.lean']!=pin:raise ValueError('kernel row source pin differs')
                checked.add(name+'.lean')
            lp=Path(entry['log']['path']);sp=Path(entry['guard_status']['path'])
            if hashlib.sha256(lp.read_bytes()).hexdigest()!=entry['log']['sha256'] or hashlib.sha256(sp.read_bytes()).hexdigest()!=entry['guard_status']['sha256']:raise ValueError('kernel durable log/status differs')
            if json.loads(sp.read_text())['state']!='finished' or 'Build completed successfully' not in lp.read_text():raise ValueError('kernel row certificate lacks terminal success')
        if checked!=set(wrapper_pins):raise ValueError('kernel selected row coverage incomplete')
        kernel_complete=True
    report=dict(schema='physical.second.selected.M.lean.literal.independent.readback.v2',original_source_pin=PIN,
        data=dict(path=str(lean),sha256=hashlib.sha256(lean.read_bytes()).hexdigest(),bytes=lean.stat().st_size),
        original_literal_polynomials_checked=count,original_fraction_pairs_checked=21,raw_named_expression_pairs_checked=25,
        original_sparse_nonzero_positions=86,original_sparse_zero_positions=1322,supported_source_rows_checked=32,
        original_named_api_pointers_checked=25,actual_row_wrapper_source_pins=wrapper_pins,
        rejected_mutations=rejected,kernel_actual_matrix_wrapper_complete=kernel_complete,ann_all_proved=False)
    out=OUT/'actual_physical_e0_second_selected_M_lean_literal_readback.json';out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
