"""Run a promoted U evaluator, retaining immutable progress and provenance.

The baseline benchmark receipt is required. No successful benchmark alone
asserts geometric identification or actual Jones annihilation.
"""
import argparse
from parallel_backend import parallel, database
import json
from pathlib import Path
from sage.all import PolynomialRing, QQ, BraidGroup, Knot
from skein_store import Store, digest
from trefoil_pipeline import DEFAULT_DB
from annihilation_checks import implementation_manifest, preserve_sources
from le_geometry import peripheral, as_curve
from u_laurent_engine import compile_diagram, evaluate, migrate
from u_optimized_pipeline import fused_trace
from annihilation_inputs import convert_trace
from annihilation_trace import ForwardTrace
from figure_eight_pipeline import immutable_export

from certification_progress import attempt, stage as progress_stage, report

RELEASE = 'u-evaluator-v2.0.0'


def benchmark_gate(path):
    receipt = json.loads(Path(path).read_text())
    if not receipt.get('all_exact_comparisons_passed') or not receipt.get('full_moment_reconstruction_tested'):
        raise ValueError('complete exact benchmark receipt required')
    if set(receipt['design']['knots']) != {'3_1', '4_1', '5_1', '5_2'}:
        raise ValueError('all four small-knot regressions required')
    improvements = {}
    for knot in receipt['design']['knots']:
        rows = [r for r in receipt['measurements'] if r['knot'] == knot]
        original = sum(r['seconds'] for r in rows if r['variant'].startswith('v1-native-color-'))
        optimized = sum(r['seconds'] for r in rows if r['variant'].startswith('v2-Laurent-r3-200-beam-50-power-'))
        if not 0 < optimized < original:
            raise ValueError('promoted Laurent variant did not improve '+knot)
        improvements[knot] = {'v1_seconds': original, 'v2_seconds': optimized, 'speedup': original/optimized}
    return receipt, improvements


def _run(knot, presentation, braid, benchmark, stage='U0', backend='laurent',
        max_states=None, migration=None, certify=False):
    receipt, improvements = benchmark_gate(benchmark)
    store = Store(DEFAULT_DB); manifest = implementation_manifest()
    design = {'release': RELEASE, 'knot': knot, 'presentation': list(presentation),
              'braid': list(braid), 'benchmark_sha256': digest(receipt),
              'stage': stage, 'backend': backend, 'migration_source': migration,
              'implementation': digest(manifest)}
    task = digest(design); preserve_sources(store, task, manifest); store.put(task, 'input', 0, design)
    print('PROMOTED TASK', task, 'release', RELEASE, 'stage', stage, 'backend', backend, flush=True)
    p, b = presentation
    if stage == 'U0':
        if backend != 'laurent':
            raise ValueError('U0 stage uses the promoted Laurent backend')
        curves = [as_curve(peripheral(p, b, 0)[0])]
        spec, compilation = compile_diagram(curves, store, r3=0 if migration else 200,
                                            beam=1000 if migration else 50)
        child = digest({'parent': task, 'compilation': compilation})
        if migration and not store.slots(child, 'laurent_frontier'):
            print('MIGRATING', migration, flush=True)
            print('MIGRATED', migrate(store, migration, curves, spec, child), flush=True)
        old = store.get(child, 'result', 0)
        if old is None:
            value, stats = evaluate(spec, store, child, max_states=max_states, progress=True)
        else:
            stats = old['stats']
        result = {'task': task, 'release': RELEASE, 'kernel_task': child,
                  'stage': 'U0', 'stats': stats, 'benchmark_improvements': improvements,
                  'full_U_computed': False, 'actual_J_annihilation_proved': False}
    else:
        with progress_stage('geometric_trace', backend=backend):
            raw, dependencies = fused_trace(p, b, store, max_states, backend)
        T = PolynomialRing(QQ, 't').fraction_field(); t = T.gen(); delta = -t**2-t**-2
        initial = list(map(str, [delta**i for i in range(len(raw))]))
        with progress_stage('handedness_calibration'):
            word = list(braid); ordinary = Knot(BraidGroup(max(map(abs, word))+1)(word)).colored_jones_polynomial(2)
            expected = sum(T(c)*t**(-4*int(e)) for e, c in ordinary.dict().items())
            matches = []
            for mirror in (False, True):
                candidate = convert_trace(raw, mirror); system = ForwardTrace(candidate, initial)
                C = system.prefix(2); q = t**-4
                if C[0][0]+(q**2+q**-2-q-q**-1)*C[1][0] == expected:
                    matches.append((mirror, candidate))
            if not matches:
                raise ValueError('independent handedness calibration failed')
            mirror, U = matches[0]
        trace = {'schema': 'geometric-inverse-Habiro-trace-input-v2', 'knot': knot,
                 'presentation': list(presentation), 'independent_braid': word, 'mirror': mirror,
                 'handedness_ambiguous_at_J2': len(matches) > 1,
                 'U_polynomial_in_z': U, 'initial': initial, 'q': 't^-4',
                 'dependencies': dependencies, 'producer': task, 'release': RELEASE,
                 'geometric_provenance_scope': 'algebraic certificate relative to independently identified framed geometric inputs; not an independent geometric proof'}
        path = immutable_export('U_v2_trace_'+knot, trace)
        result = {'task': task, 'trace_manifest': str(path), 'release': RELEASE,
                  'full_U_computed': True, 'actual_J_annihilation_proved': False}
        if certify:
            from automate_stored_annihilation import run as certify_run
            with progress_stage('stored_annihilation_certificate'):
                result['annihilation_result'] = certify_run(knot, manifest=str(path))
    store.put(task, 'result', 0, result)
    report('result_saved', task=task)
    print('COMPLETE', immutable_export('U_v2_run_'+knot, result), flush=True)
    return result


def run(knot, presentation, braid, benchmark, stage='U0', backend='laurent',
        max_states=None, migration=None, certify=False, verbose=False):
    with attempt(Store(DEFAULT_DB), verbose, knot=knot, backend=backend):
        with progress_stage('versioned_U_run'):
            return _run(knot, presentation, braid, benchmark, stage, backend,
                        max_states, migration, certify)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    from computation_resources import add_resource_arguments, resources_from_args, resources, Resources
    add_resource_arguments(ap)
    ap.add_argument('--knot', required=True); ap.add_argument('--presentation', nargs=2, type=int, required=True)
    ap.add_argument('--braid', nargs='+', type=int, required=True)
    ap.add_argument('--benchmark', required=True); ap.add_argument('--stage', choices=['U0', 'trace'], default='U0')
    ap.add_argument('--backend', choices=['laurent', 'moments', 'laurent-crt'], default='laurent')
    ap.add_argument('--max-states', type=int, default=None); ap.add_argument('--migration')
    ap.add_argument('--certify', action='store_true')
    ap.add_argument('--verbose', action='store_true', help='print durable stage and checkpoint events')
    ap.add_argument('--db',default=str(DEFAULT_DB))
    ap.add_argument('--workers',type=int,default=1)
    ap.add_argument('--parallel-stages',nargs='+')
    parsed=ap.parse_args();limits=resources_from_args(parsed);args=vars(parsed)
    for name in Resources.__dataclass_fields__:args.pop(name)
    workers=args.pop('workers');stages=args.pop('parallel_stages');db=args.pop('db')
    with resources(limits), database(db), parallel(workers,stages): run(**args)
