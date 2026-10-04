"""Assemble the unchanged 8_11 target over QQ(v,N), one offset per job.

Construct Laurent weights sparsely before entering the fraction field. All
457100 original integer coefficients and raw content are retained. Compare
the full result with the separately produced symbolic-N finite-field row.
"""
import argparse
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'aj'), str(ROOT / 'aj/bench')]
from sage.all import QQ, PolynomialRing, load, vector
from certificate_811_integrated_augmented_source_relations import origin
from monic_fraction_units import normalize_fraction_units
from literal_serialization_equal import atomic_literal_save
from streaming_sage_pickle import load
from certificate_811_target_source_sparse_solve import validate_origins
from certificate_811_target_char0_pullback import row_path, sharded_row_path, preserve

OUT = ROOT / 'out/holonomic_source/parallel_811'
RAW_SHA = '519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'


def physical_readout(step):
    """Consume the exact row, including bounded-memory sharded outputs."""
    path = row_path(step)
    sharded = sharded_row_path(step)
    if path.exists() and sharded.exists():
        raise ArithmeticError('ambiguous physical readout artifacts at offset '+str(step))
    if path.exists():
        data = load(str(path))
        fingerprint = origin(path)
    elif sharded.is_dir():
        from sharded_born_checkpoint import load_output
        data = load_output(sharded, row_only=True)
        fingerprint = origin(sharded / 'manifest.json')
    else:
        raise FileNotFoundError('missing exact physical readout at offset '+str(step))
    validate_origins(data['report'], origin)
    if (data['report']['physical_offset'] != step
            or data['report']['coefficient_field'] != 'QQ(v,N)'
            or len(data['row']) != 1319):
        raise ArithmeticError('physical readout field, offset or dimension mismatch')
    return data['row'], fingerprint


def raw_weights(P, literal, offset):
    """Convert q^e Q^j E^d at color offset using q=v^-2, Q=N^-2."""
    F = P.fraction_field()
    v, N = map(F, P.gens())
    grouped = [{} for _ in range(14)]
    for d, j, e, c in literal:
        if not 0 <= d < 14:
            raise ArithmeticError('raw operator order changed')
        key = (-2*e-2*offset*j, -2*j)
        grouped[d][key] = grouped[d].get(key, 0)+c
    weights = []
    for group in grouped:
        terms = {key: c for key, c in group.items() if c}
        a = min((key[0] for key in terms), default=0)
        b = min((key[1] for key in terms), default=0)
        numerator = P({(i-a, j-b): c for (i, j), c in terms.items()})
        weights.append(normalize_fraction_units(F(numerator)*v**a*N**b))
    return vector(F, weights)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--offset', type=int, required=True)
    ap.add_argument('--weights-only', action='store_true')
    args = ap.parse_args()
    i = args.offset
    if not 0 <= i <= 9:
        raise ValueError('target offset must be 0..9')
    started = time.perf_counter()
    destination = OUT / (('actual_raw9_raw_weights_char0_offset' if args.weights_only else
        'actual_raw9_raw_target_char0_offset')+str(i)+'.sobj')
    preserve(destination)
    rawpath = ROOT / 'out/qholo/8_11_ahat.json'
    if origin(rawpath)['sha256'] != RAW_SHA:
        raise ArithmeticError('unchanged raw operator fingerprint failed')
    literal = json.loads(rawpath.read_text())['coefficients']
    P = PolynomialRing(QQ, ['v', 'N'])
    F = P.fraction_field()
    weights = raw_weights(P, literal, i)
    modular_path = OUT / ('actual_raw9_raw_target_symbolic_N_v4_offset'+str(i)+'.sobj')
    modular = load(str(modular_path))
    G = modular['row'].base_ring()
    def specialize(f):
        denominator = f.denominator().change_ring(G)(G(4), G.gen())
        if not denominator:
            raise ArithmeticError('raw target specialization is singular')
        return G(f.numerator().change_ring(G)(G(4), G.gen()))/denominator
    if weights.apply_map(specialize).change_ring(G) != modular['raw_weights14']:
        raise ArithmeticError('literal raw weights fail independent readback')
    if args.weights_only:
        report = dict(status='unchanged_raw_weights_char0', coefficient_field='QQ(v,N)',
            offset=i, raw_operator_sha256=RAW_SHA, literal_raw_rows=len(literal),
            raw_content_divided=False, symbolic_N_readback_weights=14,
            ann_all_proved=False, inputs=[origin(rawpath), origin(modular_path)],
            seconds=time.perf_counter()-started)
        report['save_replay']='literal_numerators_denominators'
        atomic_literal_save(destination, dict(raw_weights14=weights, report=report))
        report['artifact'] = origin(destination)
        destination.with_suffix('.json').write_text(json.dumps(report, indent=2)+'\n')
        print(json.dumps(report), flush=True)
        return
    row = vector(F, 1319)
    inputs = [origin(rawpath)]
    for d, weight in enumerate(weights):
        if not weight:
            continue
        step = i+d
        if step == 0:
            row[0] = normalize_fraction_units(row[0]+weight)
        else:
            physical, fingerprint = physical_readout(step)
            inputs.append(fingerprint)
            row = vector(F,[normalize_fraction_units(a+weight*normalize_fraction_units(b))
                for a,b in zip(row,physical)])
        print(json.dumps(dict(stage='char0_raw_readout_added', target_offset=i,
            physical_offset=step, seconds=time.perf_counter()-started)), flush=True)
    if row.apply_map(specialize).change_ring(G) != modular['row']:
        raise ArithmeticError('char0 raw target fails symbolic-N readback')
    report = dict(status='unchanged_raw_target_char0_row', coefficient_field='QQ(v,N)',
        offset=i, raw_operator_sha256=RAW_SHA, literal_raw_rows=len(literal),
        raw_content_divided=False, symbolic_N_readback_coordinates=1319,
        ann_all_proved=False, inputs=inputs+[origin(modular_path)],
        seconds=time.perf_counter()-started)
    report['save_replay']='literal_numerators_denominators'
    report['scalar_units']='monic_denominator'
    atomic_literal_save(destination, dict(row=row, raw_weights14=weights, report=report))
    report['artifact'] = origin(destination)
    destination.with_suffix('.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report), flush=True)


if __name__ == '__main__':
    main()
