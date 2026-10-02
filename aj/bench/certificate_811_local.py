"""Source-derived local elimination stages for the actual 8_11 Ahat target.

sage -python aj/bench/certificate_811_local.py --stage z6

These telescopers eliminate one Racah binder, retaining every other source
label symbolically. They are not the stored Ahat and are not AnnAll proofs.
Each certificate is independently replayed after restoring the full source
gauge. Boundary/support and subsequent elimination remain explicit tasks.
"""
import argparse
import hashlib
import json
from pathlib import Path
import signal
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'aj'))
from sage.all import save, load
from knot_sum import Compiler, serialize
from knot_hypergeom import Term
from multitelescoping import from_knot_term, restore_gauge
from pretty import load as load_operator

WORD = [2, 2, -1, 2, 2, -1, -1, 2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
STAGES = {'z2': 'e1', 'z5': 'e4', 'z6': 'e4'}


def setup(stage):
    source = Compiler().compile(WORD, 4, collapse_runs=True, simplify_support=True)
    term = Term(source).unit_lattice()
    outer = STAGES[stage]
    active = from_knot_term(term.active_part([stage]), outer, [stage])
    return source, term, active


def embed_in(original, reduced):
    retained = dict(zip(map(str, original.K.ring().gens()), original.K.ring().gens()))
    values = [original.K(retained[str(x)]) for x in reduced.K.ring().gens()]
    def coefficient(c):
        return original.K(c.numerator()(*values)) / original.K(c.denominator()(*values))
    def embed(f):
        f = reduced.L(f)
        def poly(p):
            return original.R({e: coefficient(c) for e, c in p.dict().items()})
        return original.L(poly(f.numerator())) / original.L(poly(f.denominator()))
    return embed


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--stage', choices=list(STAGES), default='z6')
    ap.add_argument('--seconds', type=int, default=180)
    ap.add_argument('--reuse', action='store_true')
    ap.add_argument('--transfer', choices=list(STAGES),
                    help='transport another exactly checked local Racah certificate')
    args = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    start = time.perf_counter()
    source, term, p = setup(args.stage)
    op, _ = load_operator('8_11', 'A')
    path = ROOT / 'out/qholo/8_11_ahat.json'
    report = dict(knot='8_11', word=WORD, stage=args.stage, outer=STAGES[args.stage],
                  source_nodes=len(serialize(source)['nodes']), source_binders=term.names[1:],
                  target_order=max(b for b, j, e in op), target_terms=len(op),
                  target_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                  preparation_seconds=time.perf_counter()-start,
                  symbolic_parameters=list(map(str, p.K.ring().gens())),
                  source_guards_retained=True, fixed_Ahat_certified=False,
                  boundaries_certified=False, source_state_conversion_complete=False,
                  remaining_binders=[x for x in term.names[1:] if x != args.stage])
    print(json.dumps({k: v for k, v in report.items() if k != 'active_coefficients'}), flush=True)
    active_path = OUT / f'{args.stage}_active.sobj'
    def timeout(*_):
        raise TimeoutError('local search budget reached')
    signal.signal(signal.SIGALRM, timeout)
    signal.alarm(args.seconds)
    start = time.perf_counter()
    try:
        if args.transfer:
            _, _, previous = setup(args.transfer)
            old = load(str(OUT / f'{args.transfer}_active.sobj'))
            values = list(p.K.ring().gens())
            def coefficient(c):
                return p.K(c.numerator()(*values))/p.K(c.denominator()(*values))
            def transport(f):
                f = previous.L(f)
                def poly(q):
                    return p.R({e: coefficient(c) for e, c in q.dict().items()})
                return p.L(poly(f.numerator()))/p.L(poly(f.denominator()))
            if transport(previous.rn) != p.rn or transport(previous.rk[0]) != p.rk[0]:
                raise ArithmeticError('source families have different shift ratios')
            result = dict(old)
            result['coefficients'] = list(map(coefficient, old['coefficients']))
            result['certificates'] = list(map(transport, old['certificates']))
            report['transported_from_exact_stage'] = args.transfer
            report['active_parameter_map'] = dict(zip(map(str, previous.K.ring().gens()),
                                                      map(str, p.K.ring().gens())))
        else:
            result = (load(str(active_path)) if args.reuse else
                      p.search(3, 28, numerator_support={(i,) for i in range(0, 29, 4)},
                               kernel_method='triangular'))
        if result is None:
            report['status'] = 'bounded_ansatz_failed'
        else:
            if not p.verify(result['coefficients'], result['certificates']):
                raise ArithmeticError('active original-ratio replay failed')
            save(result, str(active_path))
            original = from_knot_term(term, STAGES[args.stage], [args.stage])
            restored = restore_gauge(original, p, result, embed_in(original, p))
            # Independent replay in the full original source, not active gauge.
            if not original.verify(restored['coefficients'], restored['certificates']):
                raise ArithmeticError('full source rational substitution failed')
            save(restored, str(OUT / f'{args.stage}_original.sobj'))
            report.update(status='exact_original_source_local_identity_verified',
                          active_matrix_shape=list(map(int, result['matrix_shape'])),
                          local_order=len(restored['coefficients'])-1,
                          exact_independent_replays=2,
                          active_coefficients=list(map(str, result['coefficients'])),
                          certificate_degrees=[(int(c.numerator().degree()),
                                                int(c.denominator().degree()))
                                               for c in result['certificates']],
                          target_link='Local relations must be closed under remaining source shifts; '
                          'stored Ahat must then be reduced to their sum of differences, with boundaries.')
    except TimeoutError:
        report['status'] = 'time_limit_reached'
    finally:
        signal.alarm(0)
    report['search_and_replay_seconds'] = time.perf_counter()-start
    (OUT / f'{args.stage}_status.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'active_coefficients'}), flush=True)


if __name__ == '__main__':
    main()
