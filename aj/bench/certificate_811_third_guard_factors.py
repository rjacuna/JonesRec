#!/usr/bin/env python3
"""Reflect literal derived source factors, with exact polynomial field bindings.

These are derived chart guards only. Their source denominator factorizations
and the original preproduct guards require separate kernel checks.
"""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parents[2]
SOURCE=ROOT/'out/holonomic_source/parallel_811/actual_integrated_third_guard_cones.json'
OUTPUT=ROOT/'lean/JonesRec/Holonomic/ThirdSourceGuardFactors811.lean'


def canonical(terms):
    result={}
    for ex,num,den in terms:
        if len(ex)!=3 or any(type(e) is not int or e<0 for e in ex) or den!='1':
            raise ValueError('Expected integral three-variable polynomial')
        key=tuple(ex);coefficient=int(num)
        if key in result or not coefficient:raise ValueError('Duplicate or zero literal monomial')
        result[key]=coefficient
    return tuple(sorted(result.items()))


def emit(terms):
    parts=[]
    for (a,b,c),coefficient in terms:
        part=f'(.int ({coefficient}))'
        for index,exponent in enumerate((a,b,c)):
            if exponent:part=f'(.mul {part} (.pow (.var {index}) {exponent}))'
        parts.append(part)
    if not parts:raise ValueError('Zero guard rejected')
    expression=parts[0]
    for part in parts[1:]:expression=f'(.add {expression} {part})'
    return expression


def main():
    raw=SOURCE.read_bytes();data=json.loads(raw)
    if data['variables']!=['v','N','X3']:raise ValueError('Wrong variable order')
    table={}
    def add(field,*items):table[tuple(sorted(items))]=field
    add('frame',((0,0,1),2),((0,0,0),-1))
    add('N_ne',((0,1,0),1));add('v_ne',((1,0,0),1))
    for a,name in [(1,'color'),(2,'color2')]:
        add(name+'Plus',((a,1,0),1),((0,0,0),1))
        add(name+'Minus',((a,1,0),1),((0,0,0),-1))
    add('oddPlus',((3,2,0),1),((0,0,0),1))
    add('oddMinus',((3,2,0),1),((0,0,0),-1))
    add('endpoint',((0,0,1),1),((0,2,0),-1))
    add('self',((2,0,1),1),((0,0,0),-1))
    add('mixed',((4,2,1),1),((0,0,0),-1))
    add('extra',((4,2,0),1),((2,0,0),-1),((0,0,0),1))
    add('extra2',((4,4,0),1),((2,2,0),-1),((0,2,0),-1),((0,0,0),1))
    lines=['import JonesRec.Holonomic.ThirdSourceGuard811',
      'import JonesRec.Recon.PolynomialCircuit',
      '/-! Literal derived source factor inventory. Original preproducts and source',
      'denominator factorizations remain separate proof obligations.',
      'Producer input SHA256: '+hashlib.sha256(raw).hexdigest()+' -/',
      'namespace JonesRec.Holonomic.ThirdSourceGuardFactors811',
      'open Recon.PolynomialCircuit ThirdSourceGuard811','noncomputable section',
      'variable {K : Type*} [Field K] [Algebra ℚ K]']
    counts={'closed':0,'strict':0}
    for i,record in enumerate(data['records']):
        terms=canonical(record['literal_factor_terms']);field=table.get(terms)
        if field is None:raise ValueError('Unproved literal factor')
        scope={'0<=k3<=n':'closed','0<=k3<n':'strict'}.get(record['scope'])
        if scope is None:raise ValueError('Unknown index domain')
        counts[scope]+=1
        regular='ProjectionRegular' if scope=='closed' else 'TransportRegular'
        lines += [f'namespace F{i}',f'def factor : Expr 3 := {emit(terms)}','omit [Algebra ℚ K] in',
          f'theorem factor_ne (v N X : K) (h : {regular} v N X) :',
          '    eval ![v,N,X] factor ≠ 0 := by',
          f'  convert h.{field} using 1 <;>',
          '    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,',
          '      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,',
          '      Int.cast_neg,Int.cast_ofNat] <;> ring',
          'theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ)'+
          (' (hk : k < n)' if scope=='strict' else '')+' :',
          '    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=',
          '  factor_ne _ _ _ ('+('projection_regular_at v hv n k' if scope=='closed' else 'transport_regular_at v hv n k hk')+')',
          '#print axioms factor_ne','#print axioms actual_ne',f'end F{i}']
    if counts!={'closed':9,'strict':14}:raise ValueError('Incomplete factor inventory')
    lines += ['end','end JonesRec.Holonomic.ThirdSourceGuardFactors811']
    OUTPUT.write_text('\n'.join(lines)+'\n')
    print(json.dumps({'source_sha256':hashlib.sha256(raw).hexdigest(),'factor_counts':counts,
      'module_sha256':hashlib.sha256(OUTPUT.read_bytes()).hexdigest(),
      'source_denominator_factorization_kernel_checked':False,'ann_all_proved':False}))


if __name__=='__main__':main()
