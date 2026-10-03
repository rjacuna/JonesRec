"""Independent sparse-integer parsing of the coordinate00/02 Lean literals."""
import argparse
import ast
import copy
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path
from certificate_811_physical_second_local_readback import parse,times,plus,scale,ONE

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
PINS={0:'2fe25644bc59ef54538563b2a31f1f2b0527546d92f4d7a7717b0f8a0656ab0f',
      2:'c156535eab363709c43f90ea7817a37b3ddd9fd8ded79f4469fa458fd6658c55'}


def read_literal(source):
    values={};variables={n:{tuple(int(i==j) for i in range(4)):Fraction(1)} for j,n in enumerate(['v','N','Y','Z'])}
    def walk(node):
        if isinstance(node,ast.Constant) and type(node.value) is int:return scale(ONE,Fraction(node.value))
        if isinstance(node,ast.Name):
            if node.id in variables:return variables[node.id]
            if node.id in values:return values[node.id]
            raise ValueError('undefined polynomial identifier in kernel literal')
        if isinstance(node,ast.UnaryOp) and isinstance(node.op,ast.USub):return scale(walk(node.operand),Fraction(-1))
        if isinstance(node,ast.BinOp):
            if isinstance(node.op,ast.Add):return plus(walk(node.left),walk(node.right))
            if isinstance(node.op,ast.Mult):return times(walk(node.left),walk(node.right))
            if isinstance(node.op,ast.Pow) and isinstance(node.right,ast.Constant) and type(node.right.value) is int and node.right.value>=0:
                out=ONE
                for _ in range(node.right.value):out=times(out,walk(node.left))
                return out
        raise ValueError('unsupported expression/operator in kernel integer literal')
    for name,raw in re.findall(r'^def ((?:p\d+(?:part\d+)?)|(?:f\d+)) \(v N Y Z : K\) : K := ([^\n]+)$',source,re.M):
        if name in values:raise ValueError('duplicate kernel literal definition')
        expr=re.sub(r': (?:K|ℕ)','',raw)
        expr=re.sub(r'(p\d+part\d+) v N Y Z',r'\1',expr)
        expr=expr.replace('^','**')
        values[name]=walk(ast.parse(expr,mode='eval').body)
    return values


def replay(c,source,data):
    if data['variables']!=['v','N','Y','Z']:raise ValueError('literal variable order changed')
    values=read_literal(source)
    for i,p in enumerate(data['polynomial_catalog']):
        if values.get('p'+str(i))!=parse(p):raise ValueError('Lean literal polynomial differs from pinned exact integer row')
    if c==2:
        for i,p in enumerate(data['named_denominator_factor_catalog']):
            if values.get('f'+str(i))!=parse(p):raise ValueError('Lean original factor differs from pinned integer atom')
    expected={f'p{i}' for i in range(len(data['polynomial_catalog']))}
    if {name for name in values if name.startswith('p') and 'part' not in name}!=expected:
        raise ValueError('kernel literal polynomial catalog is not exact')
    return len(expected)+(len(data['named_denominator_factor_catalog']) if c==2 else 0)


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.parse_args();records=[];rejected=0
    for c,pin in PINS.items():
        p=OUT/f'actual_physical_e0_second_local_coordinate{c:02d}.json';b=p.read_bytes()
        if hashlib.sha256(b).hexdigest()!=pin:raise ValueError('immutable exact local pilot changed')
        data=json.loads(b);lean=ROOT/f'lean/JonesRec/Holonomic/PhysicalSecondLocal{c:02d}Data811.lean';source=lean.read_text()
        count=replay(c,source,data)
        changed=source.replace('def p0 (v N Y Z : K) : K := 0','def p0 (v N Y Z : K) : K := 1',1)
        try:replay(c,changed,data)
        except ValueError:rejected+=1
        else:raise ValueError('corrupted literal coefficient accepted')
        changed=copy.deepcopy(data);changed['polynomial_catalog'][2][0][0][0]+=1
        try:replay(c,source,changed)
        except ValueError:rejected+=1
        else:raise ValueError('corrupted original exponent accepted')
        records.append(dict(coordinate=c,original_recipe_sha256=pin,parsed_integer_polynomials=count,
            lean_data=dict(path=str(lean),sha256=hashlib.sha256(lean.read_bytes()).hexdigest(),bytes=lean.stat().st_size)))
    report=dict(schema='actual.physical.e0.second.local.kernel.literal.independent.readback.v1',records=records,
        exact_original_variable_order=['v','N','Y','Z'],total_integer_polynomials=sum(r['parsed_integer_polynomials'] for r in records),
        independent_ast_integer_polynomial_arithmetic=True,rejected_mutations=rejected,
        actual_finite_source_law_not_claimed=True,ann_all_proved=False)
    dest=OUT/'actual_physical_e0_second_local_lean00_02_literal_readback.json';dest.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
