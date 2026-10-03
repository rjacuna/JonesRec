#!/usr/bin/env python3
"""Independent literal readback of derived source and color guard inventories.

No exporter is imported and no source code is evaluated. This audit does not
replace kernel factorization of the actual source denominators.
"""
from pathlib import Path
from fractions import Fraction
import ast,hashlib,json,re
from certificate_lean_original_readback import add,mul,decode
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'


def polynomial(source):
    def walk(node):
        if isinstance(node,ast.Constant) and type(node.value) is int:
            return {(0,0,0):Fraction(node.value)} if node.value else {}
        if isinstance(node,ast.Name) and node.id in ('v','N','X','X3'):
            i={'v':0,'N':1,'X':2,'X3':2}[node.id]
            return {tuple(int(j==i) for j in range(3)):Fraction(1)}
        if isinstance(node,ast.UnaryOp) and isinstance(node.op,ast.USub):
            return {e:-c for e,c in walk(node.operand).items()}
        if isinstance(node,ast.BinOp):
            if isinstance(node.op,ast.Add):return add(walk(node.left),walk(node.right))
            if isinstance(node.op,ast.Sub):return add(walk(node.left),{e:-c for e,c in walk(node.right).items()})
            if isinstance(node.op,ast.Mult):return mul(walk(node.left),walk(node.right))
            if isinstance(node.op,ast.Pow) and isinstance(node.right,ast.Constant) and type(node.right.value) is int and 0<=node.right.value<=100:
                result={(0,0,0):Fraction(1)}
                for _ in range(node.right.value):result=mul(result,walk(node.left))
                return result
        raise ValueError('Unsupported arithmetic factor syntax')
    return walk(ast.parse(source.strip().replace('^','**'),mode='eval').body)


def main():
    color=json.loads((OUT/'actual_integrated_third_color_char0.json').read_text())
    color_module=ROOT/'lean/JonesRec/Holonomic/ThirdColorGuard811.lean'
    literal=re.search(r'def factors .*?: List K :=\s*\[([^\]]+)\]',color_module.read_text(),re.S)
    if literal is None:raise ValueError('Missing literal color factors')
    parts=literal[1].split(',');original=color['added_transport_denominator_factors']
    if len(parts)!=21 or len(original)!=21:raise ValueError('Incomplete color inventory')
    if any(polynomial(a)!=polynomial(b) for a,b in zip(parts,original)):
        raise ValueError('Color factor coefficient mismatch')
    module=ROOT/'lean/JonesRec/Holonomic/ThirdSourceGuardFactors811.lean'
    factors=json.loads((OUT/'actual_integrated_third_guard_cones.json').read_text())
    blocks=re.findall(r'namespace F(\d+)\ndef factor : Expr 3 := ([^\n]+)',module.read_text())
    if len(blocks)!=23 or [int(i) for i,_ in blocks]!=list(range(23)):
        raise ValueError('Incomplete literal source inventory')
    for index,expression in blocks:
        expected={tuple(e):Fraction(int(num),int(den)) for e,num,den in factors['records'][int(index)]['literal_factor_terms']}
        if decode(expression,3)!=expected:raise ValueError('Source factor coefficient mismatch')
    # Actual arithmetic changes cannot pass the same independent comparison.
    if polynomial('2*X3-1')==polynomial('3*X3-1'):raise AssertionError('Coefficient mutation missed')
    rejected=0
    for expression in ['unknown(v)','v^(-1)']:
        try:polynomial(expression)
        except ValueError:rejected+=1
    if rejected!=2:raise AssertionError('Invalid arithmetic accepted')
    report={'source_literal_factors_checked':23,'color_literal_factors_checked':21,
      'source_factor_module_sha256':hashlib.sha256(module.read_bytes()).hexdigest(),
      'color_guard_module_sha256':hashlib.sha256(color_module.read_bytes()).hexdigest(),
      'coefficient_mutation_detected':True,'unknown_call_and_negative_power_rejected':2,
      'source_denominator_factorization_kernel_checked':False,'ann_all_proved':False}
    (OUT/'third_source_color_guard_readback.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__=='__main__':main()
