"""Assemble checked polynomial leaves using a separately proved domain guard.

This exports rational coefficient algebra only. Original-source bindings,
structural support and finite-source assembly remain separate obligations.
"""
import argparse
import json
from pathlib import Path
from certificate_811_third_core_common_denominator_lean import poly, emit

ROOT = Path(__file__).resolve().parents[2]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--row', type=int, required=True)
    ap.add_argument('--column', type=int, required=True)
    args = ap.parse_args()
    label = f'CommonDenominatorR{args.row}C{args.column}'
    packet = ROOT / f'out/holonomic_source/parallel_811/actual_integrated_third_core_common_denominators_R{args.row}C{args.column}.json'
    r = json.loads(packet.read_text())['rows'][0]
    assert (r['row'], r['column']) == (args.row, args.column)
    count = len(r['terms'])
    if not count:
        raise ValueError('empty relations require structural support, not this exporter')
    ns = 'JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.' + label
    dest = ROOT / 'lean/JonesRec/Holonomic/ThirdSourceCanonicalCoefficient811' / label / 'Fractions.lean'
    if dest.exists():
        raise FileExistsError(f'refusing to overwrite {dest}')
    imports = ['DirectGuard'] + [f'Denominator{i}' for i in range(count)] + ['Numerator']
    lines = [f'import {ns}.{x}' for x in imports]
    lines += ['import JonesRec.Recon.CommonDenominatorCertificate', f'namespace {ns}.Fractions',
              'noncomputable section', 'open scoped BigOperators', 'variable {K : Type*} [Field K]',
              'set_option maxRecDepth 100000', 'set_option maxHeartbeats 3000000']
    for name, key in [('a','left_numerator'),('b','left_denominator'),('c','right_numerator'),('d','right_denominator'),('m','multiplier')]:
        values = ['Recon.PolynomialCircuit.eval ![v,N,Z,Y] ' + emit(poly(t[key])) for t in r['terms']]
        lines.append(f'def {name} (v N Z Y : K) : Fin {count} → K := ![' + ',\n'.join(values) + ']')
    lines += [f'theorem denominator_identities (v N Z Y : K) (i : Fin {count}) :',
              '    (b v N Z Y i*d v N Z Y i)*m v N Z Y i = DirectGuard.denominator v N Z Y := by',
              '  fin_cases i']
    for i in range(count):
        lines += [f'  · have h := Denominator{i}.checked v N Z Y', '    apply sub_eq_zero.mp',
                  f'    convert h using 1 <;> norm_num [b,d,m,DirectGuard.denominator,Denominator{i}.circuit,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ] <;> ring!']
    lines += ['theorem numerator_zero (v N Z Y : K) :',
              f'    (∑ i : Fin {count}, (a v N Z Y i*c v N Z Y i)*m v N Z Y i) = 0 := by',
              '  have h := Numerator.checked v N Z Y',
              '  convert h using 1 <;> norm_num [Fin.sum_univ_succ,a,c,m,Numerator.circuit,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ] <;> ring!',
              'theorem fraction_identity (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :',
              f'    (∑ i : Fin {count}, (a v (v^n) ((v^k3)^2) ((v^k2)^2) i /',
              '      b v (v^n) ((v^k3)^2) ((v^k2)^2) i) *',
              '      (c v (v^n) ((v^k3)^2) ((v^k2)^2) i /',
              '      d v (v^n) ((v^k3)^2) ((v^k2)^2) i)) = 0 := by',
              '  exact Recon.CommonDenominatorCertificate.products_eq_zero _ _ _ _ _ _',
              '    (DirectGuard.nonzero_at v n k2 k3 hk)',
              '    (denominator_identities _ _ _ _) (numerator_zero _ _ _ _)',
              '#print axioms denominator_identities', '#print axioms numerator_zero', '#print axioms fraction_identity',
              'end', f'end {ns}.Fractions']
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text('\n'.join(lines)+'\n')
    print(json.dumps(dict(path=str(dest.relative_to(ROOT)), terms=count,
                         kernel_checked=False, actual_source_binding_complete=False)))

if __name__ == '__main__':
    main()
