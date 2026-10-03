#!/usr/bin/env python3
"""Small original Et P*R sums through signed common denominators."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from certificate_811_terminal_original_scalar_lean import ROOT, OUT, NS, DIR, key, load, header, lift, write
from certificate_811_terminal_first_binding import circuit

SIDE = OUT / 'actual_terminal_recovery_scalar_common.json'
PIN = '5fc927170b7d67453062d6480478d77c67b69c1c0488557e2b9b660ce5045208'
POINT_MAP = {p: i for i, p in enumerate([0, 2, 3, 4, 8, 9, 10, 14, 15, 16])}


def main():
    assert hashlib.sha256(SIDE.read_bytes()).hexdigest() == PIN
    d = json.loads(SIDE.read_text())
    old = load('actual_integrated_terminal_two_first_cleared_recipe_char0.json')
    atoms = {}
    for e in old['literal_fraction_catalog']:
        for f in e['exact_denominator_factor_recipe']['factors']:
            atoms.setdefault(key(f['polynomial']), len(atoms))

    def factor(recipe):
        unit = Fraction(int(recipe['unit_numerator']), int(recipe['unit_denominator']))
        assert unit.denominator == 1
        fs = [(atoms[key(lift(f['polynomial']))], f['multiplicity']) for f in recipe['factors']]
        assert all(a != 14 for a, _ in fs)
        expression = f'({unit.numerator} : K)'
        proof = f'(by norm_num : ({unit.numerator} : K) ≠ 0)'
        for a, m in fs:
            expression += f'*(factorValue v N 1 {a})^{m}'
            proof = f'mul_ne_zero ({proof}) (pow_ne_zero {m} (h.nonzero {a} (by decide)))'
        return expression, proof

    catalog = d['integer_polynomial_catalog']
    lines = header([NS + '.Data'], NS + '.CommonData')
    for i, polynomial in enumerate(catalog):
        lines += [f'def poly{i} : Expr 3 := {circuit(lift(polynomial))}']
    denrecipes = {}
    for e in d['scalar_identity_rows']:
        denrecipes[e['common_denominator_id']] = e['exact_signed_common_denominator_factor_recipe']
        for t in e['summands']:
            denrecipes[t['original_product_denominator_id']] = t['exact_signed_original_product_denominator_factor_recipe']
    for i, recipe in sorted(denrecipes.items()):
        expression, _ = factor(recipe)
        lines += [f'def denominatorProduct{i} (v N : K) : K := {expression}']
    lines += ['end', f'end {NS}.CommonData']
    write('CommonData.lean', lines)

    canonical = {}
    for e in d['scalar_identity_rows']:
        canonical.setdefault(e['original_scalar_fraction_id'], e)
    for sid, e in sorted(canonical.items()):
        namespace = NS + '.F' + str(sid)
        lines = header([NS + '.Denominators', NS + '.CommonData',
                        'JonesRec.Holonomic.FirstFluxCommonDenominator'], namespace)
        lines += ['open Data Denominators CommonData']
        cid = e['common_denominator_id']
        seen = {cid} | {t['original_product_denominator_id'] for t in e['summands']}
        for i in sorted(seen):
            _, proof = factor(denrecipes[i])
            lines += [f'theorem regular{i} (v N : K) (h : Regular v N 1) :',
                      f'    eval ![v,N,1] poly{i}≠0 := by',
                      f'  have hb : eval ![v,N,1] poly{i}=CommonData.denominatorProduct{i} v N := by',
                      f'    simp [poly{i},CommonData.denominatorProduct{i},TerminalFirstGuards811.factor_binding,eval] <;> ring',
                      f'  rw [hb]', f'  unfold CommonData.denominatorProduct{i}', f'  exact {proof}']
        sums = []
        tuples = []
        for n, t in enumerate(e['summands']):
            p, g, sign = POINT_MAP[t['original_point_fraction_id']], t['original71_fraction_id'], t['sign']
            signed = f'(-TerminalFirstRecipes811.originalValue v N 1 {g})' if sign == -1 else f'TerminalFirstRecipes811.originalValue v N 1 {g}'
            sums.append(f'pointValue{p} v N*{signed}')
            pid, did = t['signed_original_product_numerator_id'], t['original_product_denominator_id']
            qid, nid = t['common_over_original_product_denominator_id'], t['cleared_signed_product_numerator_id']
            tuples.append((pid, did, qid, nid))
            rawg = f'(eval ![v,N,1] TerminalFirstRecipes811.originalNumerator{g}/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator{g})'
            rawg = '-' + rawg if sign == -1 else rawg
            lines += [f'theorem product{n} (v N : K) :',
                      f'    {sums[-1]}=eval ![v,N,1] poly{pid}/eval ![v,N,1] poly{did} := by',
                      f'  change (eval ![v,N,1] pointNumerator{p}/eval ![v,N,1] pointDenominator{p})*({rawg})= _']
            if sign == -1:
                lines += ['  rw [← neg_div]']
            lines += ['  rw [div_mul_div_comm]', '  congr 1 <;>',
                      f'    simp only [pointNumerator{p},pointDenominator{p},TerminalFirstRecipes811.originalNumerator{g},',
                      f'      TerminalFirstRecipes811.originalDenominator{g},poly{pid},poly{did},eval,',
                      '      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring']
            lines += [f'theorem denominator{n} (v N : K) :',
                      f'    eval ![v,N,1] poly{did}*eval ![v,N,1] poly{qid}=eval ![v,N,1] poly{cid} := by',
                      f'  simp only [poly{did},poly{qid},poly{cid},eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring',
                      f'theorem numerator{n} (v N : K) :',
                      f'    eval ![v,N,1] poly{pid}*eval ![v,N,1] poly{qid}=eval ![v,N,1] poly{nid} := by',
                      f'  simp only [poly{pid},poly{qid},poly{nid},eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring']
        qid, nid = e['common_over_original_target_denominator_id'], e['cleared_target_numerator_id']
        lines += ['theorem target_denominator (v N : K) :',
                  f'    eval ![v,N,1] targetDenominator{sid}*eval ![v,N,1] poly{qid}=eval ![v,N,1] poly{cid} := by',
                  f'  simp only [targetDenominator{sid},poly{qid},poly{cid},eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring',
                  'theorem target_numerator (v N : K) :',
                  f'    eval ![v,N,1] targetNumerator{sid}*eval ![v,N,1] poly{qid}=eval ![v,N,1] poly{nid} := by',
                  f'  simp only [targetNumerator{sid},poly{qid},poly{nid},eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring']
        cleared = ' + '.join(f'eval ![v,N,1] poly{x[3]}' for x in tuples)
        lines += ['theorem cleared_sum (v N : K) :', f'    {cleared}=eval ![v,N,1] poly{nid} := by',
                  '  simp only [' + ','.join('poly' + str(i) for i in sorted({nid} | {x[3] for x in tuples})) +
                  ',eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring',
                  'theorem fraction_binding (v N : K) (h : Regular v N 1) :',
                  '    ' + ' + '.join(sums) + f'=targetValue{sid} v N := by',
                  f'  have hD := regular{cid} v N h',
                  '  rw [' + ','.join(f'product{i}' for i in range(len(tuples))) + ']']
        for n, (pid, did, q, clearedid) in enumerate(tuples):
            lines += [f'  have hf{n} : eval ![v,N,1] poly{pid}/eval ![v,N,1] poly{did}=',
                      f'      eval ![v,N,1] poly{clearedid}/eval ![v,N,1] poly{cid} := by',
                      f'    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular{did} v N h) hD (denominator{n} v N),numerator{n}]']
        lines += [f'  have ht : targetValue{sid} v N=eval ![v,N,1] poly{nid}/eval ![v,N,1] poly{cid} := by',
                  f'    unfold targetValue{sid}',
                  f'    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (target_regular{sid} v N h) hD (target_denominator v N),target_numerator]',
                  '  rw [' + ','.join(f'hf{i}' for i in range(len(tuples))) + ',ht]',
                  '  all_goals simp only [← add_div]', '  all_goals rw [cleared_sum]',
                  '#print axioms fraction_binding', 'end', f'end {namespace}']
        write('F' + str(sid) + '.lean', lines)
    Path('/tmp/terminal_original_scalar_common_lean_manifest.json').write_text(json.dumps(
        dict(source=PIN, entries=canonical, modules=[NS + '.F' + str(i) for i in range(18)])))
    print(json.dumps(dict(source=PIN, original_target_bindings=18, integer_polynomials=len(catalog), ann_claim=False)))


if __name__ == '__main__':
    main()
