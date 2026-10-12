"""Fresh exact small-knot U benchmarks; cached outputs are never timed as work.

Each completed measurement is an immutable event and polynomial receipt.
The native v1 evaluator is unchanged and supplies the independent reference.
"""
import argparse
import time
import json
from pathlib import Path
from sage.all import binomial
from le_geometry import peripheral, as_curve
from k811_longitude_first_jet import basis
from skein_store import Store, digest
from trefoil_pipeline import DEFAULT_DB, ROOT
from annihilation_checks import implementation_manifest, preserve_sources
from figure_eight_pipeline import immutable_export
import relative_fusion as F
from u_laurent_engine import compile_diagram, evaluate, to_legacy
from u_laurent_crt import reconstruct
from u_moment_engine import compile_curve, evaluate as moments, colors
from u_optimized_pipeline import moment_columns
from u_support import eigenvalue

KNOTS = {'3_1': (3, 1), '4_1': (5, 3), '5_1': (5, 1), '5_2': (7, 5)}


def run(knots, full_moments=False, maximum_color=None):
    store = Store(DEFAULT_DB); manifest = implementation_manifest()
    design = {'schema': 'U-v1-v2-fresh-benchmark-v1', 'knots': knots,
              'full_moments': full_moments, 'maximum_color': maximum_color,
              'benchmark_attempt_ns': time.time_ns(),
              'implementation': digest(manifest), 'timing': 'fresh exact computation; same process; shared warm local-rule caches'}
    task = digest(design); preserve_sources(store, task, manifest); store.put(task, 'input', 0, design)
    records = []
    for knot in knots:
        p, b = KNOTS[knot]; points = peripheral(p, b, 0)[0]
        maximum = (p-1)//2 if maximum_color is None else maximum_color
        references = []
        def timed(name, compute):
            start = time.perf_counter(); answer = compute(); elapsed = time.perf_counter()-start
            record = {'knot': knot, 'variant': name, 'seconds': elapsed}
            records.append(record); store.event(task, 'measurement', **record)
            print('BENCH', json.dumps(record), flush=True)
            return answer, record
        for j in range(maximum+1):
            def native():
                return F.evaluate([as_curve(points)]+(basis(1) if j else []), [1]+([j] if j else []), max_states=100000)[0]
            value, record = timed('v1-native-color-'+str(j), native)
            references.append(value)
            store.put(task, 'reference', knot+':'+str(j), F.encode_poly(value))
        for r3, beam in ((0, 1000), (200, 1000), (0, 50), (200, 50)):
            powers = []; total = 0
            for j in range(maximum+1):
                def laurent():
                    spec, _ = compile_diagram([as_curve(points)]+basis(j), r3=r3, beam=beam)
                    value, stats = evaluate(spec, max_states=100000)
                    return to_legacy(value), stats
                (value, stats), record = timed('v2-Laurent-r3-'+str(r3)+'-beam-'+str(beam)+'-power-'+str(j), laurent)
                total += record['seconds']; powers.append(value)
                colored = sum((-1)**k*binomial(j-k, k)*powers[j-2*k] for k in range(j//2+1))
                assert colored == references[j], (knot, j, r3, 'exact full-coordinate mismatch')
                record['peak_states'] = stats['peak_states']; record['exact_match'] = True
            print('TOTAL', knot, 'Laurent-r3', r3, 'beam', beam, total, flush=True)
        spec, _ = compile_diagram([as_curve(points)])
        (value, receipt), record = timed('v2-symbolic-A-CRT-U0', lambda: reconstruct(spec))
        assert to_legacy(value) == references[0]
        record.update(primes=receipt['prime_count'], exact_match=True)
        diagram, _ = compile_curve(points)
        for a, bb in ((0, 0), (1, 0), (1, 1)):
            baseline = None
            for method in ('forward', 'bilinear', 'fraction-free'):
                (value, stats), record = timed('v2-moments-'+method+'-'+str(a)+':'+str(bb),
                                               lambda: moments(diagram, a, bb, method=method))
                if baseline is None:
                    baseline = value
                assert value == baseline
                values = colors(value, maximum)
                for j, output in enumerate(values):
                    expected = references[j](x=eigenvalue(a), xp=eigenvalue(a), y=eigenvalue(2*bb))
                    assert output == expected, (knot, j, a, bb, 'dual pairing mismatch')
                record.update(peak_states=stats['peak_states'], exact_match=True)
        if full_moments:
            (polynomials, dependencies, bound), record = timed('v2-full-moment-coordinate-reconstruction',
                    lambda: moment_columns(points, maximum, method='bilinear', progress=True))
            for j, polynomial in enumerate(polynomials):
                value = F.P(sum(c*F.xx**(2*i)*F.yy**v for (i, v), c in polynomial.dict().items()))
                expected = references[j](xp=F.xx)
                assert value == expected, (knot, j, 'full moment reconstruction mismatch')
            record.update(exact_match=True, bound=bound, nodes=len(dependencies))
        store.put(task, 'completed_knot', knot, {'exact_comparisons_passed': True,
                  'measurements': [r for r in records if r['knot'] == knot]})
    result = {'design': design, 'task': task, 'measurements': records,
              'all_exact_comparisons_passed': True, 'full_moment_reconstruction_tested': full_moments}
    store.put(task, 'result', 0, result)
    print('RECEIPT', immutable_export('U_versions_benchmark', result), flush=True)
    return result


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--knots', nargs='+', choices=list(KNOTS), default=list(KNOTS))
    ap.add_argument('--full-moments', action='store_true')
    ap.add_argument('--maximum-color', type=int)
    args = ap.parse_args(); run(args.knots, args.full_moments, args.maximum_color)
