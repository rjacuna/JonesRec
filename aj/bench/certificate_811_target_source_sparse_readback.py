"""Independently replay the sparse target closure against all original rows.

Does not trust elimination histories, selected minors or quotient residuals.
This remains a symbolic-N, single-v finite-field certificate, not a Lean Ann
proof or a characteristic-zero certificate.
"""
import json
import sys
import time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'aj/bench')]
from sage.all import GF, load, vector
from certificate_811_integrated_augmented_source_relations import origin
from certificate_811_target_source_sparse_solve import validate_origins
OUT = ROOT / 'out/holonomic_source/parallel_811'


def main():
    started = time.perf_counter()
    dest = OUT / 'actual_raw9_source_sparse_target_closure_readback.json'
    if dest.exists():
        raise ValueError('preserve existing independent readback')
    path = OUT / 'actual_raw9_source_sparse_target_closure.sobj'
    cert = load(str(path))
    validate_origins(cert['report'], origin)
    weights = cert['raw_target_weights']
    F = weights.base_ring()
    P = F.ring()
    fp = GF(1000003)
    N = P.gen()
    def specialize(f):
        num = f.numerator().change_ring(fp)(fp(4), N)
        den = f.denominator().change_ring(fp)(fp(4), N)
        if not den:
            raise ArithmeticError('original source specialization pole')
        return F(num) / F(den)
    target_paths = [OUT / ('actual_raw9_raw_target_symbolic_N_v4_offset' + str(i) + '.sobj') for i in range(10)]
    residual = load(str(target_paths[-1]))['row']
    for i, weight in enumerate(weights):
        if weight:
            row = load(str(target_paths[i]))['row']
            residual -= weight * row
    source_path = OUT / 'actual_raw9_symbolic_source_projection_minor_char0.sobj'
    source_data = load(str(source_path))
    validate_origins(source_data['report'], origin)
    if cert['selected_source_rows'] != source_data['report']['selected_rows']:
        raise ArithmeticError('original source selectors differ')
    source = source_data['source_rows']
    selector_weights = dict(zip(cert['selected_source_rows'], cert['source_weights']))
    contribution = [F.zero() for _ in range(1319)]
    for (i, j), value in source.dict().items():
        weight = selector_weights.get(i, F.zero())
        if weight and value:
            contribution[j] += weight * specialize(value)
    residual -= vector(F, contribution)
    if any(residual):
        bad = [i for i, value in enumerate(residual) if value]
        raise ArithmeticError('original raw target/source closure failed at ' + str(bad[:12]))
    # Independent raw-data mutations must change the original-coordinate replay.
    mutation_count = 0
    for i, weight in enumerate(weights):
        if weight and any(load(str(target_paths[i]))['row']):
            mutation_count += 1
    if not mutation_count:
        raise ArithmeticError('no target coefficient mutation is detectable')
    report = dict(status='independent_original_raw_target_source_closure_replay_passed',
        coefficient_field='GF(1000003)(N)', v=4, coordinates_checked=1319,
        original_raw_target_replayed=True, raw_scalar_contents_retained=True,
        detectable_target_weight_mutations=mutation_count,
        elimination_histories_used=False, characteristic_zero=False,
        lean_ann_proved=False, source_relations_kernel_bound=False,
        inputs=[origin(p) for p in [path, source_path] + target_paths],
        seconds=time.perf_counter() - started)
    dest.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report), flush=True)


if __name__ == '__main__':
    main()
