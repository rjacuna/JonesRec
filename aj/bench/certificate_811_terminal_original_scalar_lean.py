#!/usr/bin/env python3
"""Render original Et scalar literals and bounded canonical-recovery checks.

Inputs are immutable source fractions.  The renderer never changes the
operator, supplies a source-zero premise, or evaluates a singular transport.
"""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from certificate_811_terminal_first_binding import circuit

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
NS = 'JonesRec.Holonomic.TerminalOriginalScalar811'
DIR = ROOT / 'lean/JonesRec/Holonomic/TerminalOriginalScalar811'
PINS = {
    'actual_terminal_original_canonical_recovery_scalar_recipe.json':
        '8e1b4f72fcaa2701fc55af520bcdbac3368f24f7d970abb701354c799bcd5d0f',
    'actual_integrated_second_face_source_recipe_selected_row3.json':
        '98d53c266e064b65d489c754e1d430cd38f7dab1e0b9271079a75eba2731bd93',
    'actual_integrated_terminal_two_first_cleared_recipe_char0.json':
        '0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4',
}


def load(name):
    p = OUT / name
    raw = p.read_bytes()
    if hashlib.sha256(raw).hexdigest() != PINS[name]:
        raise ValueError('immutable source changed: ' + str(p))
    return json.loads(raw)


def key(terms):
    return tuple(sorted((tuple(e), Fraction(int(a), int(b))) for e, a, b in terms))


def lift(terms):
    return [[e + [0], a, b] for e, a, b in terms]


def write(name, lines):
    DIR.mkdir(parents=True, exist_ok=True)
    (DIR / name).write_text('\n'.join(lines) + '\n')


def header(imports, namespace):
    return [*[f'import {x}' for x in imports], '',
            f'namespace {namespace}', 'open Recon.PolynomialCircuit TerminalFirstRecipes811',
            'open scoped Matrix BigOperators', 'noncomputable section',
            'variable {K : Type*} [Field K]',
            'set_option maxHeartbeats 3000000', 'set_option maxRecDepth 100000',
            'set_option linter.unusedSimpArgs false']


def main():
    scalar = load('actual_terminal_original_canonical_recovery_scalar_recipe.json')
    point = load('actual_integrated_second_face_source_recipe_selected_row3.json')
    old = load('actual_integrated_terminal_two_first_cleared_recipe_char0.json')
    atoms = {}
    for e in old['literal_fraction_catalog']:
        for f in e['exact_denominator_factor_recipe']['factors']:
            atoms.setdefault(key(f['polynomial']), len(atoms))
    assert len(atoms) == 20
    # Signed original P fractions.  Equal raw pairs alone are deduplicated.
    point_entries = point['terminal']['original_pointwise_embedding44x16']['entries']
    pcat, pids, ptable = [], {}, [[None] * 8 for _ in range(11)]
    for e in point_entries:
        if e['row'] % 4 or e['column'] % 2:
            continue
        r, a = e['row'] // 4, e['column'] // 2
        pair = {n: [[powers[:2], b, c] for powers, b, c in e[n]]
                for n in ('numerator', 'denominator')}
        assert all(not any(powers[2:]) for n in ('numerator', 'denominator')
                   for powers, _, _ in e[n])
        k = (key(pair['numerator']), key(pair['denominator']))
        if k not in pids:
            pids[k] = len(pcat)
            pair['exact_denominator_factor_recipe'] = e['exact_denominator_factor_recipe']
            pcat.append(pair)
        ptable[r][a] = pids[k]

    lines = header(['JonesRec.Holonomic.TerminalFirstGuards811',
                    'JonesRec.Holonomic.SecondSourceTerminalSource811',
                    'JonesRec.Holonomic.TerminalFirstRecovery811'], NS + '.Data')
    lines += ['', '/-! Literal original Et scalar fractions and original point P.',
              'Source Et scalar SHA256: ' + PINS[next(iter(PINS))] + '. -/']
    recipes = []
    for prefix, catalog in [('target', scalar['literal_fraction_catalog2']), ('point', pcat)]:
        for i, e in enumerate(catalog):
            for n in ('numerator', 'denominator'):
                lines += [f'def {prefix}{n.title()}{i} : Expr 3 := {circuit(lift(e[n]))}']
            lines += [f'def {prefix}Value{i} (v N : K) : K :=',
                      f'  eval ![v,N,1] {prefix}Numerator{i}/eval ![v,N,1] {prefix}Denominator{i}']
            recipe = e['exact_denominator_factor_recipe']
            fs = []
            for f in recipe['factors']:
                terms = f['polynomial']
                terms = lift(terms) if len(terms[0][0]) == 2 else [
                    [powers[:2] + [0], a, b] for powers, a, b in terms]
                assert not any(powers[2:] for powers, _, _ in terms if any(powers[2:]))
                atom = atoms.get(key(terms))
                sign = 1
                if atom is None:
                    neg = [[powers, str(-int(a)), b] for powers, a, b in terms]
                    atom = atoms.get(key(neg))
                    sign = -1
                if atom is None or atom == 14:
                    raise ValueError('unrecognized endpoint-safe denominator factor')
                fs.append((atom, sign, int(f['multiplicity'])))
            unit = Fraction(int(recipe['unit_numerator']), int(recipe['unit_denominator']))
            assert unit.denominator == 1
            for _, sign, m in fs:
                unit *= sign ** m
            expression = f'({unit.numerator} : K)'
            for atom, _, m in fs:
                expression += f'*(factorValue v N 1 {atom})^{m}'
            lines += [f'def {prefix}DenominatorProduct{i} (v N : K) : K := {expression}']
            recipes.append((prefix, i, unit.numerator, fs))
    ids = [[None] * 6 for _ in range(11)]
    for e in scalar['scalar11x6_entries']:
        ids[e['row']][e['column']] = e['fraction_id']
    for name, table, size in [('target', ids, 18), ('point', ptable, len(pcat))]:
        for r, row in enumerate(table):
            lines += [f'def {name}Ids{r} : Fin {len(row)} → Option (Fin {size}) := ![' +
                      ','.join('none' if i is None else f'some {i}' for i in row) + ']']
        lines += [f'def {name}Ids (r : Fin 11) : Fin {len(table[0])} → Option (Fin {size}) :=',
                  '  ![' + ','.join(f'{name}Ids{r}' for r in range(11)) + '] r',
                  f'def {name}Value (v N : K) (i : Fin {size}) : K :=',
                  '  ![' + ','.join(f'{name}Value{i} v N' for i in range(size)) + '] i',
                  f'def {name}Opt (v N : K) : Option (Fin {size}) → K',
                  '  | none => 0', f'  | some i => {name}Value v N i',
                  f'def {name}Matrix (v N : K) : Matrix (Fin 11) (Fin {len(table[0])}) K :=',
                  f'  fun r c => {name}Opt v N ({name}Ids r c)']
    lines += ['end', f'end {NS}.Data']
    write('Data.lean', lines)

    lines = header([NS + '.Data'], NS + '.Denominators') + ['open Data']
    for prefix, i, unit, fs in recipes:
        lines += [f'theorem {prefix}_binding{i} (v N : K) :',
                  f'    eval ![v,N,1] {prefix}Denominator{i}={prefix}DenominatorProduct{i} v N := by',
                  f'  simp [{prefix}Denominator{i},{prefix}DenominatorProduct{i},TerminalFirstGuards811.factor_binding,eval] <;> ring']
        proof = f'(by norm_num : ({unit} : K) ≠ 0)'
        for a, _, m in fs:
            proof = f'mul_ne_zero ({proof}) (pow_ne_zero {m} (h.nonzero {a} (by decide)))'
        lines += [f'theorem {prefix}_regular{i} (v N : K) (h : Regular v N 1) :',
                  f'    eval ![v,N,1] {prefix}Denominator{i} ≠ 0 := by',
                  f'  rw [{prefix}_binding{i}]', f'  unfold {prefix}DenominatorProduct{i}',
                  f'  exact {proof}',
                  f'#print axioms {prefix}_binding{i}', f'#print axioms {prefix}_regular{i}']
    lines += ['end', f'end {NS}.Denominators']
    write('Denominators.lean', lines)

    lines = header([NS + '.Denominators'], NS + '.Point') + ['open Data Denominators']
    lines += [
        'theorem v_ne (v N : K) (h : Regular v N 1) : v≠0 := by',
        '  simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 16 (by decide)',
        'theorem N_ne (v N : K) (h : Regular v N 1) : N≠0 := by',
        '  simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 15 (by decide)',
    ]
    for name, expression, product, a, b in [
            ('S', 'v^2-1', '(v-1)*(v+1)', 17, 18),
            ('T', 'v^4*N^2-1', '(v^2*N-1)*(v^2*N+1)', 12, 13),
            ('C', 'v^6*N^4-1', '(v^3*N^2-1)*(v^3*N^2+1)', 5, 6)]:
        lines += [f'theorem {name}_ne (v N : K) (h : Regular v N 1) : {expression}≠0 := by',
                  f'  rw [show {expression}={product} by ring]',
                  '  exact mul_ne_zero',
                  f'    (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero {a} (by decide))',
                  f'    (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero {b} (by decide))']
    bindings = [
        ('(1 : K)', None, None),
        ('SecondSourceTerminalSource811.mixedClosedFactor v', 'v^2-1', 'S_ne v N h'),
        ('SecondSourceTerminalSource811.mixedPoleFactor v N', 'v^2*N^2',
         'mul_ne_zero (pow_ne_zero 2 (v_ne v N h)) (pow_ne_zero 2 (N_ne v N h))'),
        ('SecondSourceTerminalSource811.mixedTopFactor v N', 'v^6*N^4-1', 'C_ne v N h'),
        ('SecondSourceTerminalSource811.mixedClosedFactor v', 'v^2-1', 'S_ne v N h'),
        ('SecondSourceTerminalSource811.mixedPoleFactor v N', 'v^2*N^2',
         'mul_ne_zero (pow_ne_zero 2 (v_ne v N h)) (pow_ne_zero 2 (N_ne v N h))'),
        ('SecondSourceTerminalSource811.mixedTopFactor v N', 'v^6*N^4-1', 'C_ne v N h'),
        ('SecondSourceTerminalSource811.selfClosedFactor v N', 'N^2*(v^2-1)*(v^4*N^2-1)',
         'mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (N_ne v N h)) (S_ne v N h)) (T_ne v N h)'),
        ('SecondSourceTerminalSource811.selfPoleFactor v N', 'v^2*N^4*(v^2-1)*(v^4*N^2-1)',
         'mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (v_ne v N h)) '
         '(pow_ne_zero 4 (N_ne v N h))) (S_ne v N h)) (T_ne v N h)'),
        ('SecondSourceTerminalSource811.selfTopFactor v N', 'v^4*N^2-1', 'T_ne v N h'),
    ]
    for i, (expression, denominator, proof) in enumerate(bindings):
        lines += [f'theorem binding{i} (v N : K) (h : Regular v N 1) :',
                  f'    pointValue{i} v N={expression} := by']
        if denominator is None:
            lines += [f'  simp [pointValue{i},pointNumerator{i},pointDenominator{i},eval]']
        else:
            basename = expression.split()[0]
            lines += [f'  unfold pointValue{i} {basename}',
                      f'  apply (div_eq_div_iff (point_regular{i} v N h) ({proof})).mpr',
                      f'  simp only [pointNumerator{i},pointDenominator{i},eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring']
        lines += [f'#print axioms binding{i}']
    lines += ['theorem matrix_binding (v N : K) (h : Regular v N 1) :',
              '    pointMatrix v N=SecondSourceTerminalSource811.terminalIncidentMatrix v N := by',
              '  funext r a', '  fin_cases r <;> fin_cases a <;>',
              '    simp only [pointMatrix,pointIds,' + ','.join(f'pointIds{i}' for i in range(11)) +
              ',pointOpt,pointValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;>',
              '    simp [SecondSourceTerminalSource811.terminalIncidentMatrix,' +
              ','.join(f'binding{i} v N h' for i in range(10)) + ']',
              '#print axioms matrix_binding', 'end', f'end {NS}.Point']
    write('Point.lean', lines)
    manifest = dict(source_pins=PINS, namespace=NS, point_catalog=pcat,
                    point_table=ptable, target_table=ids)
    Path('/tmp/terminal_original_scalar_lean_manifest.json').write_text(json.dumps(manifest))
    print(json.dumps(dict(namespace=NS, target_fractions=18, point_fractions=len(pcat),
                          nonzero_positions=24, production_ann_claim=False)))


if __name__ == '__main__':
    main()
