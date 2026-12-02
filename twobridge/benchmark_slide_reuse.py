"""Fresh-process 5_2 U/V checks with both slide families reconstructed.

Geometry is prepared once; no saved slide polynomial is passed to execute.
The archived slides and matrices are read only after reconstruction.
"""
import argparse
import contextlib
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'twobridge/symbolic_fusion_runtime'),
               str(ROOT / 'twobridge'), str(ROOT)]


def prepare(path, reference_design):
    from benchmark_separate_insertions import factor_at_existing_cut
    from fusion_certification import runtime_design
    from production_geometry import ProductionGeometry
    original = json.loads(reference_design.read_text())
    design = factor_at_existing_cut(original)
    compiled = runtime_design(ProductionGeometry.construct(7, 5).compile_sources())
    for side in ('left', 'right'):
        design['designs'][side] = compiled['designs'][side]
    del design['saved_slides']
    path.write_text(json.dumps(design, indent=2) + '\n')


def child(args):
    from run import execute, decode_columns
    from quantum_longitude import K
    from sage.all import matrix
    run = args.out.resolve()
    run.mkdir(parents=True, exist_ok=False)
    with (run / 'run.log').open('w') as log, contextlib.redirect_stdout(log):
        start = time.monotonic()
        values, receipt = execute(args.design, run, workers=args.workers,
            backend=args.backend, half_first=True, task_cache=False,
            reuse_prefixes=False, reserve=0, interval=60,
            algebraic_insertions='separate')
        seconds = time.monotonic() - start
    # Independent expected answers never enter the evaluator.
    reference = ROOT / 'out/algebraic_meridian_20261029/5_2_result.json'
    prior = json.loads(reference.read_text())
    exact = {side: values[side] == matrix(K, prior['matrices'][side])
             for side in ('U', 'V')}
    expected = json.loads(args.reference_design.read_text())['saved_slides']
    slides = {side: decode_columns(json.loads((run / 'results' / (side + '_columns.json')).read_text()))
              == decode_columns(expected[side]) for side in ('left', 'right')}
    result = {'seconds': seconds, 'exact_U_V': exact, 'exact_slide_families': slides,
              'entries_checked': 32, 'slide_polynomials_checked': 12,
              'peak_states': receipt['peak_fusion_states'],
              'slide_evaluation': receipt.get('slide_evaluation'),
              'execution': receipt['execution'],
              'source_pin': receipt['source_pin'],
              'matrices': {s: [[str(v) for v in row] for row in values[s].rows()]
                           for s in ('U', 'V')}}
    (run / 'comparison.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items() if k not in ('source_pin', 'matrices')}), flush=True)
    if not all(exact.values()) or not all(slides.values()):
        raise AssertionError('Exact reconstruction differs from the archived result.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--design', type=Path)
    parser.add_argument('--reference-design', type=Path, required=True, help='Archived whole-halves design with saved slide columns.')
    parser.add_argument('--trials', type=int, default=3)
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--backend', choices=('resident', 'central'), default='resident')
    parser.add_argument('--child', action='store_true')
    args = parser.parse_args()
    if args.child:
        return child(args)
    if args.trials < 1:
        parser.error('--trials must be positive')
    args.out.mkdir(parents=True, exist_ok=False)
    design = args.design.resolve() if args.design else args.out.resolve() / 'design.json'
    if args.design is None:
        prepare(design, args.reference_design)
    records = []
    for index in range(args.trials):
        run = args.out.resolve() / ('trial-' + str(index + 1))
        subprocess.run([sys.executable, str(Path(__file__).resolve()), '--child',
            '--out', str(run), '--design', str(design), '--backend', args.backend,
            '--reference-design', str(args.reference_design.resolve()),
            '--workers', str(args.workers)], check=True,
            env={**os.environ, 'OPENBLAS_NUM_THREADS': '1', 'OMP_NUM_THREADS': '1'})
        records.append(json.loads((run / 'comparison.json').read_text()))
    summary = {'scope': 'Fresh Sage processes and checkpoints; includes slide and U/V evaluation, excludes geometry preparation and Sage startup.',
               'design': str(design), 'design_sha256': hashlib.sha256(design.read_bytes()).hexdigest(),
               'median_seconds': statistics.median(r['seconds'] for r in records),
               'all_exact': all(all(r['exact_U_V'].values()) and all(r['exact_slide_families'].values()) for r in records),
               'records': records}
    (args.out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print('MEDIAN', summary['median_seconds'], 'ALL_EXACT', summary['all_exact'], flush=True)


if __name__ == '__main__':
    main()
