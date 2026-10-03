#!/usr/bin/env python3
"""Kernel-reflect original projection denominators and their factor products.

The pilot retains all29 original denominators and244 coordinate references.
It does not assert a quotient-source identity or annihilation.
"""
from pathlib import Path
import hashlib,json
from certificate_811_third_guard_factors import canonical,emit
from certificate_lean_original_readback import decode,mul,add
ROOT=Path(__file__).resolve().parents[2]
SOURCE=ROOT/'out/holonomic_source/parallel_811/actual_integrated_third_denominator_products_char0.json'
OUTPUT=ROOT/'lean/JonesRec/Holonomic/ThirdProjectionDenominators811.lean'


def main():
    raw=SOURCE.read_bytes();document=json.loads(raw)
    if document['variables']!=['v','N','X3']:raise ValueError('Wrong variable order')
    group=document['second_projection']
    if group['scope']!='0<=k3<=n':raise ValueError('Wrong projection domain')
    fields={}
    def known(name,*pairs):fields[tuple(sorted(pairs))]=name
    known('N_ne',((0,1,0),1));known('v_ne',((1,0,0),1))
    known('frame',((0,0,1),2),((0,0,0),-1))
    for a,name in [(1,'color'),(2,'color2')]:
        for sign,suffix in [(1,'Plus'),(-1,'Minus')]:known(name+suffix,((a,1,0),1),((0,0,0),sign))
    for sign,suffix in [(1,'Plus'),(-1,'Minus')]:known('odd'+suffix,((3,2,0),1),((0,0,0),sign))
    factors=group['primitive_integer_factors'];denominators=group['unique_original_denominators']
    coordinates=group['nonzero_matrix_coordinate_denominator_indices']
    if len(factors)!=9 or len(denominators)!=29 or len(coordinates)!=244:raise ValueError('Incomplete projection inventory')
    lines=['import JonesRec.Holonomic.ThirdSourceGuard811',
      'import JonesRec.Recon.PackedModularCircuit',
      '/-! Original29 projection denominators with exact factor product bindings.',
      'Source denominator artifact SHA256: '+hashlib.sha256(raw).hexdigest()+' -/',
      'namespace JonesRec.Holonomic.ThirdProjectionDenominators811',
      'open Recon.PolynomialCircuit ThirdSourceGuard811','noncomputable section',
      'variable {K : Type*} [Field K]',
      'set_option maxRecDepth 100000',
      'set_option maxHeartbeats 2000000',
      'set_option exponentiation.threshold 100000000']
    definitions={};masses={};degrees={}
    for i,factor in enumerate(factors):
        if factor['index']!=i:raise ValueError('Unordered factor index')
        terms=canonical(factor['literal_terms']);field=fields.get(terms)
        if field is None:raise ValueError('Missing exact primitive factor guard')
        name=f'P{i}';definitions[name]=emit(terms)
        masses[i]=sum(abs(c) for _,c in terms)
        degrees[i]=[max(e[j] for e,_ in terms) for j in range(3)]
        lines += [f'def {name} : Expr 3 := {definitions[name]}',
          f'theorem {name}_ne (v N X : K) (h : ProjectionRegular v N X) :',
          f'    eval ![v,N,X] {name} ≠ 0 := by',
          f'  convert h.{field} using 1',f'  all_goals simp [{name},eval]',
          '  all_goals ring']
    checks=[]
    for i,denominator in enumerate(denominators):
        terms=canonical(denominator['literal_original_denominator_terms'])
        unit_num,unit_den=map(int,denominator['rational_unit'])
        if unit_den!=1 or abs(unit_num)!=1:raise ValueError('Pilot requires signed unit one; no unit silently discarded')
        product=f'(.int ({unit_num}))';mass=abs(unit_num);degree=[0,0,0]
        field_product=f'({unit_num} : K)'
        nonzero_proof='one_ne_zero' if unit_num==1 else '(neg_ne_zero.mpr one_ne_zero)'
        seen=set()
        for factor,exponent in denominator['primitive_integer_factor_multiplicities']:
            if type(factor) is not int or type(exponent) is not int or factor in seen or not 0<=factor<9 or exponent<=0:
                raise ValueError('Invalid primitive factor multiplicity')
            seen.add(factor)
            product=f'(.mul {product} (.pow P{factor} {exponent}))'
            field_product=f'({field_product}*(eval ![v,N,X] P{factor})^{exponent})'
            nonzero_proof=f'(mul_ne_zero {nonzero_proof} (pow_ne_zero {exponent} (P{factor}_ne v N X h)))'
            mass*=masses[factor]**exponent
            degree=[a+exponent*b for a,b in zip(degree,degrees[factor])]
        original=emit(terms)
        if decode(original,3)!=decode(product,3,definitions):raise ArithmeticError('Original denominator factor product mismatch')
        limit=max(degree+[max(e[j] for e,_ in terms) for j in range(3)])+1
        total_mass=mass+sum(abs(c) for _,c in terms);base=1<<max(1,total_mass.bit_length())
        lines += [f'namespace D{i}',f'def original : Expr 3 := {original}',
          f'def factored : Expr 3 := {product}',
          'def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)',
          'theorem factor_binding (v N X : K) :',
          '    eval ![v,N,X] original=eval ![v,N,X] factored := by',
          '  apply sub_eq_zero.mp',
          f'  have hc := check_sound crossCircuit {limit} {base} [{base}] 0 (by decide) ![v,N,X]',
          '  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc',
          'theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :',
          '    eval ![v,N,X] original ≠ 0 := by',
          '  rw [factor_binding]',
          f'  have hn : {field_product} ≠ 0 := {nonzero_proof}',
          '  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn',
          'theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :',
          '    eval ![v,v^n,v^(2*k)] original ≠ 0 :=',
          '  denominator_ne _ _ _ (projection_regular_at v hv n k)',
          '#print axioms factor_binding','#print axioms denominator_ne',
          '#print axioms actual_denominator_ne',f'end D{i}']
        checks.append({'denominator_index':i,'degree_guard':limit,'base':base})
    seen=set()
    for row,col,den in coordinates:
        if any(type(x) is not int for x in (row,col,den)) or not 0<=row<176 or not 0<=col<130 or not 0<=den<29 or (row,col) in seen:
            raise ValueError('Invalid original coordinate denominator reference')
        seen.add((row,col))
    literal=','.join(f'(({row},{col}),{den})' for row,col,den in coordinates)
    lines += [f'def coordinateDenominators : List ((ℕ × ℕ) × ℕ) := [{literal}]',
      'theorem coordinate_checks : coordinateDenominators.all (fun x =>',
      '    decide (x.1.1<176 ∧ x.1.2<130 ∧ x.2<29)) = true := by decide',
      'theorem coordinate_reference_bounds : ∀ x ∈ coordinateDenominators,',
      '    x.1.1<176 ∧ x.1.2<130 ∧ x.2<29 := by',
      '  intro x hx',
      '  have h := List.all_eq_true.mp coordinate_checks x hx',
      '  simpa only [decide_eq_true_eq] using h',
      '#print axioms coordinate_checks','#print axioms coordinate_reference_bounds',
      'end','end JonesRec.Holonomic.ThirdProjectionDenominators811']
    OUTPUT.write_text('\n'.join(lines)+'\n')
    report={'source_sha256':hashlib.sha256(raw).hexdigest(),'module_sha256':hashlib.sha256(OUTPUT.read_bytes()).hexdigest(),
      'primitive_factors':9,'original_denominators':29,'original_coordinate_references':244,'checks':checks,
      'kernel_build_passed':False,'source_transport_identity_kernel_bound':False,'ann_all_proved':False}
    (ROOT/'out/holonomic_source/parallel_811/projection_denominator_export.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__=='__main__':main()
