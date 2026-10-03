#!/usr/bin/env python3
"""Literal original terminal Et table and bounded scalar-times-tail leaves."""
import hashlib
import json
from pathlib import Path
from fractions import Fraction

from certificate_811_terminal_original_scalar_lean import ROOT, OUT, NS, key, load, header, lift
from certificate_811_terminal_first_binding import circuit
from certificate_lean_original_readback import mul

FULL = OUT / 'actual_terminal_original_canonical_recovery_readback.json'
PIN = '09b42067e65a5a38a3e74fbed2f0d429fae76016e37e2cbf593c50c7f43431cc'
DEST = ROOT / 'lean/JonesRec/Holonomic/TerminalOriginalTensor811'
TNS = 'JonesRec.Holonomic.TerminalOriginalTensor811'


def write(name, lines):
    DEST.mkdir(parents=True, exist_ok=True)
    text = '\n'.join(lines) + '\n'
    text = text.replace('open Recon.PolynomialCircuit TerminalFirstRecipes811', 'open Recon.PolynomialCircuit\nopen TerminalFirstRecipes811 (Regular factorValue)')
    (DEST / name).write_text(text)


def poly(terms):
    return {tuple(e): Fraction(int(a), int(b)) for e, a, b in terms if int(a)}


def main():
    assert hashlib.sha256(FULL.read_bytes()).hexdigest() == PIN
    full = json.loads(FULL.read_text())
    old = load('actual_integrated_terminal_two_first_cleared_recipe_char0.json')
    scalar = load('actual_terminal_original_canonical_recovery_scalar_recipe.json')
    atoms = {}
    for e in old['literal_fraction_catalog']:
        for f in e['exact_denominator_factor_recipe']['factors']:
            atoms.setdefault(key(f['polynomial']), len(atoms))
    scalarids = {(e['row'], e['column']): e['fraction_id'] for e in scalar['scalar11x6_entries']}
    pointers, links = [[None] * 12 for _ in range(44)], {}
    for e in full['original_Et44x12_sparse']:
        r, c, fid = e['row'], e['column'], e['original_fraction_id']
        assert r % 2 == c % 2
        sid = scalarids[r // 4, c // 2]
        tail = r % 4 >= 2
        assert fid not in links or links[fid] == (sid, tail)
        links[fid] = (sid, tail)
        pointers[r][c] = fid
    assert len(links) == 52
    tailnum = poly([[[2, 2, 0, 0], '-1', '1'], [[4, 4, 0, 1], '1', '1'],
                    [[8, 6, 0, 0], '1', '1'], [[10, 8, 0, 1], '-1', '1']])
    # This numerator is the expanded v²N²*C*(v²N²Z-1).
    tailden = poly([[[2, 2, 0, 0], '-1', '1'], [[0, 0, 0, 1], '1', '1'],
                    [[4, 2, 0, 0], '1', '1'], [[2, 0, 0, 1], '-1', '1']])
    # The denominator is (v²-1)*(v²N²-Z).
    tailnum = {e: -a for e, a in tailnum.items()}
    recipes = []
    lines = header([NS + '.Data'], TNS + '.Data') + [
        'open TerminalOriginalScalar811.Data',
        '/-! All 52 original signed Et pairs and all 528 literal pointers.',
        'Immutable original coefficient readback SHA256: ' + PIN + '. -/']
    for i, e in enumerate(full['original_fraction_catalog4']):
        raw = e['original_fraction4']
        assert not any(powers[2] for n in ('numerator', 'denominator') for powers, _, _ in raw[n])
        for n in ('numerator', 'denominator'):
            lines += [f'def original{n.title()}{i} : Expr 4 := {circuit(raw[n])}']
        lines += [f'def originalValue{i} (v N Y Z : K) : K :=',
                  f'  eval ![v,N,Y,Z] originalNumerator{i}/eval ![v,N,Y,Z] originalDenominator{i}']
        sf = scalar['literal_fraction_catalog2'][links[i][0]]
        sn = poly([[powers + [0, 0], a, b] for powers, a, b in sf['numerator']])
        sd = poly([[powers + [0, 0], a, b] for powers, a, b in sf['denominator']])
        if links[i][1]:
            sn, sd = mul(sn, tailnum), mul(sd, tailden)
        assert mul(poly(raw['numerator']), sd) == mul(sn, poly(raw['denominator']))
        recipe = e['exact_fraction3']['exact_denominator_factor_recipe']
        unit = Fraction(int(recipe['unit_numerator']), int(recipe['unit_denominator']))
        assert unit.denominator == 1
        fs = []
        for f in recipe['factors']:
            k = key(f['polynomial'])
            if any(powers[2] for powers, _, _ in f['polynomial']):
                assert k == key([[[0, 0, 1], '1', '1'], [[2, 2, 0], '-1', '1']])
                fs.append(('lowerPole v N Z', f['multiplicity'], None))
                unit *= (-1) ** f['multiplicity']
            else:
                a = atoms[k]
                assert a != 14
                fs.append((f'factorValue v N 1 {a}', f['multiplicity'], a))
        expression = f'({unit.numerator} : K)'
        for term, m, _ in fs:
            expression += f'*({term})^{m}'
        lines += [f'def originalDenominatorProduct{i} (v N Z : K) : K := {expression}']
        recipes.append((i, unit.numerator, fs))
    # lowerPole occurs in products above, so place its definition before them.
    first = next(i for i, s in enumerate(lines) if s.startswith('def original'))
    lines.insert(first, 'def lowerPole (v N Z : K) : K := v^2*N^2-Z')
    for r, row in enumerate(pointers):
        lines += [f'def originalIds{r} : Fin 12 → Option (Fin 52) := ![' +
                  ','.join('none' if i is None else f'some {i}' for i in row) + ']']
    lines += ['def originalIds (r : Fin 44) : Fin 12 → Option (Fin 52) :=',
              '  ![' + ','.join(f'originalIds{r}' for r in range(44)) + '] r',
              'def originalValue (v N Y Z : K) (i : Fin 52) : K :=',
              '  ![' + ','.join(f'originalValue{i} v N Y Z' for i in range(52)) + '] i',
              'def originalOpt (v N Y Z : K) : Option (Fin 52) → K',
              '  | none => 0', '  | some i => originalValue v N Y Z i',
              'def originalMatrix (v N Y Z : K) : Matrix (Fin 44) (Fin 12) K :=',
              '  fun r c => originalOpt v N Y Z (originalIds r c)',
              'end', f'end {TNS}.Data']
    write('Data.lean', lines)
    for i, unit, fs in recipes:
        namespace = TNS + '.F' + str(i)
        lines = header([TNS + '.Data', NS + '.Denominators', NS + '.Point'], namespace)
        lines += ['open Data TerminalOriginalScalar811.Data TerminalOriginalScalar811.Denominators',
                  'theorem denominator_binding (v N Y Z : K) :',
                  f'    eval ![v,N,Y,Z] originalDenominator{i}=originalDenominatorProduct{i} v N Z := by',
                  f'  simp [originalDenominator{i},originalDenominatorProduct{i},lowerPole,TerminalFirstGuards811.factor_binding,eval] <;> ring']
        proof = f'(by norm_num : ({unit} : K) ≠ 0)'
        for term, m, a in fs:
            guard = 'hA' if a is None else f'(h.nonzero {a} (by decide))'
            proof = f'mul_ne_zero ({proof}) (pow_ne_zero {m} {guard})'
        lines += ['theorem denominator_regular (v N Y Z : K) (h : Regular v N 1)',
                  '    (hA : lowerPole v N Z≠0) :',
                  f'    eval ![v,N,Y,Z] originalDenominator{i}≠0 := by',
                  '  rw [denominator_binding]', f'  unfold originalDenominatorProduct{i}', f'  exact {proof}']
        sid, tail = links[i]
        suffix = '*SecondSourceTerminalPoint811.positiveRatio v N Z' if tail else ''
        lines += ['theorem fraction_binding (v N Y Z : K) (h : Regular v N 1)',
                  '    (hA : lowerPole v N Z≠0) :',
                  f'    originalValue{i} v N Y Z=targetValue{sid} v N{suffix} := by',
                  f'  unfold originalValue{i} targetValue{sid}']
        if tail:
            lines += ['  unfold SecondSourceTerminalPoint811.positiveRatio',
                      '  rw [div_mul_div_comm]',
                      '  apply (div_eq_div_iff (denominator_regular v N Y Z h hA)',
                      f'    (mul_ne_zero (target_regular{sid} v N h)',
                      '      (mul_ne_zero (TerminalOriginalScalar811.Point.S_ne v N h) hA))).mpr']
        else:
            lines += [f'  apply (div_eq_div_iff (denominator_regular v N Y Z h hA) (target_regular{sid} v N h)).mpr']
        lines += ['  have hZ : (![v,N,Y,Z] : Fin 4 → K) 3=Z := rfl', f'  simp only [originalNumerator{i},originalDenominator{i},targetNumerator{sid},targetDenominator{sid},lowerPole,eval,hZ,',
                  '    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring',
                  '#print axioms denominator_binding', '#print axioms denominator_regular',
                  '#print axioms fraction_binding', 'end', f'end {namespace}']
        write('F' + str(i) + '.lean', lines)
    Path('/tmp/terminal_original_tensor_lean_manifest.json').write_text(json.dumps(
        dict(source=PIN, fraction_links=links, pointers=pointers, modules=[TNS + '.F' + str(i) for i in range(52)])))
    print(json.dumps(dict(namespace=TNS, original_fractions=52, original_nonzero_entries=96,
                          exact_preflight_fraction_cross_checks=52, ann_claim=False)))


if __name__ == '__main__':
    main()
