"""Pin the selected M86 to the three already proved actual-source matrix APIs.

Reads original literal coefficients and row selectors independently. This is
coefficient provenance and exact polynomial replay; a new kernel wrapper is
still needed to assemble the sparse selected matrix equality.
"""
import ast
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path
from certificate_811_physical_second_local_readback import parse,times,plus,scale,ONE
from certificate_811_physical_second_primitive_top_readback import fr,mul,same
from certificate_lean_original_readback import decode

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'


def pin(p):
    b=p.read_bytes();return dict(path=str(p),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))


def polynomial_expression(expr):
    variables={s:{tuple(int(i==j) for i in range(4)):Fraction(1)} for j,s in enumerate(['v','N','Y','Z'])}
    def walk(n):
        if isinstance(n,ast.Constant) and type(n.value) is int:return scale(ONE,n.value)
        if isinstance(n,ast.Name) and n.id in variables:return variables[n.id]
        if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):return scale(walk(n.operand),-1)
        if isinstance(n,ast.BinOp):
            if isinstance(n.op,ast.Add):return plus(walk(n.left),walk(n.right))
            if isinstance(n.op,ast.Sub):return plus(walk(n.left),scale(walk(n.right),-1))
            if isinstance(n.op,ast.Mult):return times(walk(n.left),walk(n.right))
            if isinstance(n.op,ast.Pow) and isinstance(n.right,ast.Constant) and type(n.right.value) is int and n.right.value>=0:
                answer=ONE
                for _ in range(n.right.value):answer=times(answer,walk(n.left))
                return answer
        raise ValueError('unsupported literal direct coefficient syntax')
    return walk(ast.parse(re.sub(r':\s*K','',expr).replace('^','**').strip(),mode='eval').body)


def split_vector(raw):
    parts=[];start=depth=0
    for i,c in enumerate(raw):
        depth+=int(c=='(')-int(c==')')
        if c==',' and depth==0:parts.append(raw[start:i]);start=i+1
    parts.append(raw[start:])
    return parts


def main():
    paths={
        'schema':OUT/'actual_physical_e0_second_primitive_source_schema.json',
        'catalog':OUT/'actual_integrated_third_selected_primitive_recipe_char0_rows4.json',
        'remaining_source':OUT/'actual_integrated_first_k2_lower_rank4_child_recipe.json',
        'remaining_literal':ROOT/'lean/JonesRec/Holonomic/FirstK2RemainingRows811/Definitions.lean',
        'remaining_binding':ROOT/'lean/JonesRec/Holonomic/FirstK2RemainingBinding811.lean',
        'direct':ROOT/'lean/JonesRec/Holonomic/SecondSourceDirectBinding811.lean',
        'child':ROOT/'lean/JonesRec/Holonomic/SecondSourceChild811.lean',
        'index':ROOT/'lean/JonesRec/Holonomic/ThirdSourceIndex811.lean',
        'node':ROOT/'lean/JonesRec/Holonomic/ChannelLocalRational811.lean',
        'assembly':ROOT/'lean/JonesRec/Holonomic/SecondSourceAssembly811.lean'}
    for key,expected in [('schema','92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d'),('catalog','9bc9300c20193cd8c3ba1b8a6ed77e3bdc7bb74167c56d0c6bfba20a9433805e'),('remaining_source','171a3f059a7f9171aea8e3654fcec69477f858adcd9b0578a478f6ae91170339')]:
        if pin(paths[key])['sha256']!=expected:raise ValueError('original selected M source pin changed')
    schema=json.loads(paths['schema'].read_text());catalog=json.loads(paths['catalog'].read_text())
    remaining=json.loads(paths['remaining_source'].read_text());text=paths['remaining_literal'].read_text()
    literals=dict(re.findall(r'^def (original(?:Numerator|Denominator)\d+) : Expr 4 := ([^\n]+)$',text,re.M))
    original_pairs={i:(decode(literals[f'originalNumerator{i}'],4),decode(literals[f'originalDenominator{i}'],4)) for i in range(40)}
    rowids={name:[int(x) for x in values.split(',')] for name,values in re.findall(r'^def (rowIds[01][0-3]) : Fin 44 → Fin 40 := !\[([^\]]+)\]$',text,re.M)}
    directtext=paths['direct'].read_text();direct=[]
    for part,nextpart in [('Numerator','Denominator'),('Denominator','denominatorFactor')]:
        raw=re.search(r'def literal'+part+r'.*? :=\s*!\[(.*?)\]\s*\n\ndef '+('literal'+nextpart if nextpart=='Denominator' else nextpart),directtext,re.S)[1]
        direct.append([polynomial_expression(s) for s in split_vector(raw)])
    if any(len(a)!=7 for a in direct):raise ValueError('literal direct coefficient inventory changed')
    direct_pairs=list(zip(*direct))
    incident=[[0,1,2,3,None,None,None,None,None,None],
              [None,None,4,None,None,None,None,None,None,None],
              [None,None,None,4,None,None,None,None,None,None],
              [None,None,None,None,0,1,None,2,3,None],
              [None,None,None,None,0,None,5,2,None,6],
              [None,None,None,None,None,None,None,4,None,None],
              [None,None,None,None,None,None,None,None,4,None],
              [None,None,None,None,None,None,None,None,None,4]]
    compact=lambda s:re.sub(r'\s+','',s)
    expected='!['+','.join('!['+','.join('0' if i is None else f'literalCoefficient v N Y {i}' for i in row)+']' for row in incident)+']'
    body=re.search(r'def originalIncidentMatrix.*? :=\s*(.*?)\n\ntheorem original_incident_binding',directtext,re.S)[1]
    if compact(body)!=compact(expected):raise ValueError('actual original direct incident table differs from readback selectors')
    nodebody=re.search(r'def nodeFlat.*? :=\s*(.*?)\n\ndef leafFlat',paths['index'].read_text(),re.S)[1]
    expectednode='''ChannelState811.upper
      (-v*(v^2*X3*X2-1)/(X2*(v^2-1)^2))
      ((v^2*N^2-X3)*(v^2*N^2-X2)/(N^2*X3*X2*v*(v^2-1)^2*(v^6*N^4-1)))
      ((v^2*N^2-X3)*(v^4*N^2*X3-1)/(N^2*X3*v*(v^2-1)^2))'''
    if compact(nodebody)!=compact(expectednode):raise ValueError('actual named nodeFlat source expression differs')
    childbody=re.search(r'def childScalar.*? :=\s*(.*?)\n\ntheorem child_scalar_binding',paths['child'].read_text(),re.S)[1]
    if compact(childbody)!=compact('-Y*(v^2-1)^2*(v^2*N^2-Y)/(v*(v^2*Y-1)^2*(N^2-Y))'):
        raise ValueError('actual named child scalar source expression differs')
    actual_groups={1:0,2:1,3:2,5:3,6:4,7:5,8:6,9:7}
    # Exact nodeFlat(v,N,Z,Y), copied as a named source expression and pinned
    # to both the proved node API and the square-flat definition above.
    def p(s):return polynomial_expression(s)
    node=[(p('-v*(v^2*Y*Z-1)'),p('Z*(v^2-1)^2')),
          (p('(v^2*N^2-Y)*(v^2*N^2-Z)'),p('N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)')),
          (p('(v^2*N^2-Y)*(v^4*N^2*Y-1)'),p('N^2*Y*v*(v^2-1)^2'))]
    child=(p('-Y*(v^2-1)^2*(v^2*N^2-Y)'),p('v*(v^2*Y-1)^2*(N^2-Y)'))
    zero=({},ONE);sparse={(r['row'],r['column']):r['fraction_id'] for r in schema['selected_original_M2_sparse86']}
    supported=sorted(dict(schema['original_F44_sparse32']));records=[];zeros=0
    def enc(poly):return [[list(e),str(c.numerator),str(c.denominator)] for e,c in sorted(poly.items())]
    for r in supported:
        group,tail=divmod(r,4)
        for c in range(44):
            cg,ct=divmod(c,4);tailnode=None
            if tail%2==ct%2:
                tb,cb=tail//2,ct//2
                tailnode={(0,0):0,(0,1):1,(1,1):2}.get((tb,cb))
            if group in [0,4]:
                rr=int(group==4);rid=rowids[f'rowIds{rr}{tail}'][c];value=original_pairs[rid]
                recipe=dict(kind='original_remaining',row=rr,tail=tail,column=c,literal_pair_id=rid,
                    kernel_api='FirstK2RemainingBinding811.original_remaining_matrix_at')
                # Check the immutable source itself, not just its rendered pair.
                saved={e['column']:e['original_fraction'] for e in remaining['incident_records'][rr]['original_M2_rows'][tail]['original_M2_source44_sparse']}.get(c)
                if saved:
                    lift=lambda rows:{tuple(e[i] for i in [0,1,3,4]):Fraction(int(a),int(b)) for e,a,b in rows}
                    if value!=(lift(saved['numerator']),lift(saved['denominator'])):raise ValueError('original remaining source pair differs')
                elif value[0]:raise ValueError('original remaining source zero changed')
            elif group==10:
                value=mul(child,node[tailnode]) if cg==10 and tailnode is not None else zero
                recipe=dict(kind='original_child',tail=tail,column_tail=ct,node_upper_entry=tailnode,
                    kernel_api='SecondSourceChild811.flatChildMatrix')
            else:
                i=actual_groups[group];sid=incident[i][cg] if cg<10 else None
                value=mul(direct_pairs[sid],node[tailnode]) if sid is not None and tailnode is not None else zero
                recipe=dict(kind='original_direct',incident=i,tail=tail,column_group=cg,column_tail=ct,
                    literal_scalar_id=sid,node_upper_entry=tailnode,kernel_api='SecondSourceDirectBinding811.originalDirectMatrix')
            original=zero if (r,c) not in sparse else fr(catalog['literal_coefficient_catalog'][sparse[r,c]]['literal_flat_fraction'])
            same(value,original,'selected original M entry differs from proved actual matrix recipe')
            if (r,c) not in sparse:
                zeros+=1;continue
            records.append(dict(row=r,column=c,original_M_fraction_id=sparse[r,c],actual_matrix_recipe=recipe,
                exact_named_product_fraction=dict(numerator=enc(value[0]),denominator=enc(value[1])),
                original_numerator_times_named_denominator=enc(times(original[0],value[1])),
                named_numerator_times_original_denominator=enc(times(value[0],original[1]))))
    if len(records)!=86 or len({r['original_M_fraction_id'] for r in records})!=21:raise ValueError('selected M sparse inventory incomplete')
    result=dict(schema='actual.physical.second.selected.M86.actual.matrix.independent.recipe.v1',sources={k:pin(p) for k,p in paths.items()},
        variables=['v','N','Y','Z'],actual_serialization='index=4*group+tail;tailbits=(tail//2,tail%2)',strict_natural_scope='Field/QGeneric; k2<n; k3 any natural',
        supported_F_source_rows32=supported,selected_M86=records,original_selected_fraction_count21=21,
        literal_zero_matrix_positions_checked=zeros,literal_direct_scalar_pairs7=[dict(numerator=enc(a),denominator=enc(b)) for a,b in direct_pairs],
        named_node_upper_pairs3=[dict(numerator=enc(a),denominator=enc(b)) for a,b in node],
        named_child_scalar_pair=dict(numerator=enc(child[0]),denominator=enc(child[1])),
        exact_sparse_polynomial_cross_multiplications_complete=True,actual_source_transport_already_proved=True,
        selected_literal_kernel_matrix_wrapper_complete=False,no_raw_M2_terminal_evaluation=True,ann_all_proved=False)
    dest=OUT/'actual_physical_e0_second_selected_M_actual_matrix_recipe.json'
    if dest.exists() and json.loads(dest.read_text())!=result:raise ValueError('preserve original selected M matrix recipe')
    dest.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps(dict(artifact=pin(dest),original_nonzero_positions=len(records),original_zero_positions=zeros,
        exact_selected_original_fractions=21,kernel_wrapper_complete=False)),flush=True)


if __name__=='__main__':main()
