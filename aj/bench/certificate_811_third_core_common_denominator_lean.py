"""Export separately bounded polynomial leaves; never lower rational trees."""
import argparse
import hashlib
import json
from pathlib import Path
from certificate_811_target_born_dense_lean import I, A, M, P, V, fold, emit, mass, sub

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'

def poly(entries):
    return fold([fold([I(int(c))] + [P(V(j), n) for j, n in enumerate(e) if n], M, I(1))
                 for e, c in entries], A, I(0))

def degrees(e):
    if e[0] == 'int': return [0] * 4
    if e[0] == 'var': return [int(i == e[1]) for i in range(4)]
    if e[0] == 'pow': return [x * e[2] for x in degrees(e[1])]
    a, b = degrees(e[1]), degrees(e[2])
    return [max(x, y) for x, y in zip(a, b)] if e[0] == 'add' else [x+y for x,y in zip(a,b)]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--row', type=int, default=20)
    ap.add_argument('--column', type=int, default=11)
    ap.add_argument('--max-packed-bits', type=int, default=50000000)
    ap.add_argument('--ring-guard', action='store_true', help='check the product guard by ring normalization instead of packed evaluation')
    ap.add_argument('--omit-guard', action='store_true', help='use a separately kernel-proved original-domain common-denominator guard')
    args = ap.parse_args()
    path = OUT / f'actual_integrated_third_core_common_denominators_R{args.row}C{args.column}.json'
    packet = json.loads(path.read_text())
    record = packet['rows'][0]
    D = poly(record['common_denominator'])
    terms = [{k: poly(t[k]) for k in ('left_numerator', 'left_denominator', 'right_numerator', 'right_denominator', 'multiplier')}
             for t in record['terms']]
    leaves = [(f'Denominator{i}', sub(M(M(t['left_denominator'], t['right_denominator']), t['multiplier']), D))
              for i,t in enumerate(terms)]
    product = fold([M(t['left_denominator'], t['right_denominator']) for t in terms], M, I(1))
    if not args.omit_guard:
        leaves.append(('Guard', sub(M(D, poly(record['guard_multiplier'])), product)))
    total = fold([M(M(t['left_numerator'], t['right_numerator']), t['multiplier']) for t in terms], A, I(0))
    leaves.append(('Numerator', total))
    profiles = []
    for label, expr in leaves:
        ds = degrees(expr); L = max(ds) + 1; bits = max(1, mass(expr).bit_length())
        packed = bits * (1 + sum(ds[i]*(L+1)**i for i in range(4)))
        profiles.append(dict(label=label, degrees=ds, degree_guard=L, base_bits=bits, packed_bits_bound=packed))
    report = dict(source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(), row=args.row, column=args.column,
                  original_recipes_retained=True, leaves=profiles, kernel_checked=False, actual_source_binding_complete=False,
                  product_guard_omitted=args.omit_guard, product_guard_backend='ring' if args.ring_guard else 'packed', common_denominator_nonzero_still_required=True)
    if max(p['packed_bits_bound'] for p in profiles if not (args.ring_guard and p['label'] == 'Guard')) > args.max_packed_bits:
        report['status'] = 'deferred_oversized_common_denominator_leaf'
    else:
        label = f'CommonDenominatorR{args.row}C{args.column}'
        ns = 'JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.' + label
        dest = ROOT / 'lean/JonesRec/Holonomic/ThirdSourceCanonicalCoefficient811' / label
        dest.mkdir(parents=True, exist_ok=True)
        pre = [f'namespace {ns}', 'noncomputable section', 'variable {K : Type*} [Field K]',
               'set_option maxRecDepth 100000', 'set_option maxHeartbeats 3000000',
               'set_option exponentiation.threshold 100000000']
        for (name, expr), profile in zip(leaves, profiles):
            base = 1 << profile['base_bits']
            proof = (['  simp only [circuit, Recon.PolynomialCircuit.eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]', '  ring']
                     if args.ring_guard and name == 'Guard' else
                     [f'  exact Recon.PolynomialCircuit.check_sound circuit {profile["degree_guard"]} {base} [{base}] 0 (by decide) ![v,N,Z,Y]'])
            lines = ['import JonesRec.Recon.PackedModularCircuit'] + pre + [
                f'def circuit : Recon.PolynomialCircuit.Expr 4 := {emit(expr)}',
                'theorem checked (v N Z Y : K) : Recon.PolynomialCircuit.eval ![v,N,Z,Y] circuit = 0 := by',
                *proof,
                '#print axioms checked', 'end', f'end {ns}']
            # Each module uses its own namespace to avoid duplicate circuit names.
            lines = [line.replace(ns, ns + '.' + name) for line in lines]
            (dest / f'{name}.lean').write_text('\n'.join(lines)+'\n')
        report.update(status='bounded_polynomial_leaves_exported', namespace=ns, path=str(dest.relative_to(ROOT)))
    dest_report = OUT / f'actual_integrated_third_core_common_denominator_R{args.row}C{args.column}_kernel_export.json'
    dest_report.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report), flush=True)

if __name__ == '__main__': main()
