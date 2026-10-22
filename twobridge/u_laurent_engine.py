"""Versioned, durable color-one relative bracket over ZZ[A^+-1,x,xp,y].

The v1 hybrid evaluator remains unchanged. This backend retains its integer
port labels, so old frontiers can be migrated without repeating contractions.
Modular fibers keep A symbolic; no parameter evaluation is used.
"""
import argparse
import time
from parallel_backend import ProcessMap, width
from pathlib import Path
from sage.all import ZZ, is_prime
import graph_bracket as G
import relative_fusion as F
from skein_store import Store, digest
from annihilation_checks import implementation_manifest, preserve_sources
from skein_checkpoints import save_frontier, load_frontier, latest_frontier
from computation_resources import current_resources
from figure_eight_fused_residual import diagram_record

VERSION = 'u-laurent-v2.0.0'
PAIRS = ((-1, ((0, 1), (2, 3))), (1, ((0, 3), (1, 2))))


def encode(poly):
    return [[*m, int(c)] for m, c in sorted(poly.items()) if c]


def decode(record):
    return {tuple(row[:4]): int(row[4]) for row in record if row[4]}


def multiply(a, b, prime=None):
    out = {}
    for m, c in a.items():
        for n, d in b.items():
            key = tuple(x+y for x, y in zip(m, n))
            out[key] = out.get(key, 0)+c*d
    if prime:
        return {m: c % prime for m, c in out.items() if c % prime}
    return {m: c for m, c in out.items() if c}


def compile_diagram(curves, store=None, r3=0, beam=1000):
    """Compile once, binding complete sources before any geometric work."""
    manifest = implementation_manifest()
    design = {'schema': VERSION+'-diagram', 'geometry': diagram_record(curves),
              'r3_iterations': int(r3), 'beam_width': int(beam),
              'implementation': digest(manifest)}
    task = digest(design)
    if store:
        preserve_sources(store, task, manifest)
        store.put(task, 'input', 0, design)
        old = store.get(task, 'diagram', 0)
        if old is not None:
            return old, task
    edges, loops = G.from_curves(curves)
    metadata, loopcolors = F.component_metadata(curves, [1]*len(curves))
    if len(metadata) != len(edges)//4 or len(loopcolors) != len(loops):
        raise ValueError('crossing/loop enumeration mismatch')
    original = len(metadata)
    raw = {'edges': [[v, h, u, j, *w] for (v, h), ((u, j), w) in sorted(edges.items())],
           'loops': [list(w) for w in loops], 'factor': [[0,0,0,0,1]],
           'order': list(range(original)), 'original_crossings': original,
           'contracted_crossings': original, 'design': design}
    spec = prepare_connectivity(raw, r3=r3, beam=beam)
    if store:
        store.put(task, 'diagram', 0, spec)
    return spec, task


def prepare_connectivity(spec, *, r3=200, beam=50):
    """Production preparation of an existing color-one marked crossing graph.

    Shared by compile_diagram and the public connectivity enhancement API.
    """
    edges = edges_of(spec)
    metadata = {v:(1,1) for v,h in edges}
    edges, factor = F.simplify_uncolored(edges, metadata)
    if r3:
        edges, extra = G.level_simplify(edges, iterations=r3)
        factor = factor*extra
    vertices = sorted({v for v, h in edges})
    ren = {v: i for i, v in enumerate(vertices)}
    edges = G.relabel_edges(edges,ren)
    order = G.crossing_order(edges, beam_width=beam)
    factor = G.Poly(decode(spec['factor']))*factor
    return dict(spec, edges=[[v, h, u, j, *w] for (v, h), ((u, j), w) in sorted(edges.items())],
                factor=encode(factor.d), order=order, contracted_crossings=len(order),
                **G.component_data(edges))


def edges_of(spec):
    edges={(v, h): ((u, j), (x, y)) for v, h, u, j, x, y in spec['edges']}
    if 'component_roles' in spec:
        edges=G.ComponentEdges(edges,{(v,h):role for v,h,role in spec['component_roles']})
    return edges


def old_coefficient(record):
    """Accept precisely integral Laurent coefficients, never discard poles."""
    out = {}
    for a, b, d, expression in record:
        value = F.R(expression)
        den = value.denominator().dict()
        if len(den) != 1:
            raise ValueError('old frontier has a non-Laurent denominator')
        power, coefficient = next(iter(den.items()))
        for e, c in value.numerator().dict().items():
            integer = ZZ(c/coefficient)
            key = (int(e-power), int(a), int(b), int(d))
            out[key] = out.get(key, 0)+int(integer)
    return {m: c for m, c in out.items() if c}


def migrate(store, source_task, curves, spec, target_task, layer=None):
    """Exact arithmetic migration, bound to the old immutable input/frontier.

    Only the identical diagram and ordering can reuse intermediate states.
    This preserves the original geometric-input assumption, not a new proof
    that the old frontier was computed correctly.
    """
    old = store.get(source_task, 'input', 0)
    if old is None or old.get('geometry') != diagram_record(curves):
        raise ValueError('migration geometry mismatch')
    if old.get('colors') != [1]*len(curves):
        raise ValueError('migration requires all colors one')
    baseline = compile_diagram(curves)[0]
    for key in ('edges', 'order', 'loops', 'factor'):
        if spec[key] != baseline[key]:
            raise ValueError('cannot migrate across diagram/order changes')
    # The old task must have been made by these exact legacy evaluators.
    import hashlib
    from fusion_tangle import KL
    for name, sha in old.get('sources', {}).items():
        p = Path(KL.__file__) if name == 'recoupling.py' else Path(__file__).with_name(name)
        if hashlib.sha256(p.read_bytes()).hexdigest() != sha:
            raise ValueError('legacy evaluator changed: '+name)
    slots = store.slots(source_task, 'frontier')
    if not slots:
        raise ValueError('no source frontier')
    layer = max(map(int, slots)) if layer is None else int(layer)
    snapshot = store.get(source_task, 'frontier', layer)
    if snapshot['layer'] != layer or not 0 <= layer <= len(spec['order']):
        raise ValueError('invalid source layer')
    decoded = {tuple(tuple(e) for e in key): old_coefficient(value)
               for key, value in snapshot['states']}
    def provenance(manifest):
        store.put(target_task, 'migration', layer,
                  {'source_task': source_task, 'source_frontier_sha256': digest(snapshot),
                   'target_frontier_sha256': digest(manifest), 'exact_integral_Laurent_conversion': True})
    save_frontier(store, target_task, layer, snapshot['peak'], decoded, before_publish=provenance)
    return layer


def evaluate(spec, store=None, task=None, prime=None, max_states=None,
             checkpoint_every=5, progress=False):
    if prime is not None and (not is_prime(prime) or prime == 2):
        raise ValueError('odd prime required')
    if checkpoint_every < 1:
        raise ValueError('positive checkpoint cadence required')
    if store is not None and task is None:
        raise ValueError('task identity required')
    binding = {'diagram': digest(spec), 'prime': prime, 'engine': VERSION}
    if current_resources().frontier_storage == 'disk':
        from disk_frontier import evaluate_disk
        if store: store.put(task, 'coefficient_domain', 0, binding)
        return evaluate_disk(spec, store, task, binding, VERSION, prime, max_states, checkpoint_every)
    edges = edges_of(spec); order = spec['order']; start = 0; peak = 1
    states = {(): {(0, 0, 0, 0): 1}}; started = time.monotonic()
    if store:
        store.put(task, 'coefficient_domain', 0, binding)
        start, old = latest_frontier(store, task)
        if old is not None:
            if old['layer'] != start or start > len(order):
                raise ValueError('invalid Laurent checkpoint')
            states = load_frontier(store, task, old)
            peak = old['peak']
    from certification_progress import report
    report('kernel_started', task=task, resumed_layer=start, total_layers=len(order), states=len(states))
    done = set(order[:start]); terms = sum(map(len, states.values()))
    def save(layer):
        if store:
            save_frontier(store, task, layer, peak, states)
    def batch_step(work):
        v, completed, chunk = work
        new = {}
        for key,value in chunk:
            for exponent,pair in PAIRS:
                target,loops = G.step_match(key,v,pair,edges,completed)
                factor = G.factor_loops(loops).d
                dst = new.setdefault(target,{})
                for (e,a,b,d),c in value.items():
                    for (ee,aa,bb,dd),cc in factor.items():
                        mon = (e+ee+exponent,a+aa,b+bb,d+dd)
                        dst[mon] = dst.get(mon,0)+c*cc
        return new
    with ProcessMap('frontier',batch_step,key=digest(spec)) as mapper:
      for index in range(start, len(order)):
        v = order[index]; new = {}
        items = list(states.items())
        size = max(1,(len(items)+width('frontier')*4-1)//(width('frontier')*4))
        work = ((v,done,items[j:j+size]) for j in range(0,len(items),size))
        for _,part in mapper.results(work):
            for key,poly in part.items():
                dst = new.setdefault(key,{})
                for mon,c in poly.items(): dst[mon] = dst.get(mon,0)+c
        if prime:
            states = {k: {m: c % prime for m, c in p.items() if c % prime} for k, p in new.items()}
        else:
            states = {k: {m: c for m, c in p.items() if c} for k, p in new.items()}
        states = {k: p for k, p in states.items() if p}; done.add(v)
        peak = max(peak, len(states)); terms = sum(map(len, states.values()))
        guarded = max_states is not None and len(states) > max_states
        if (index+1) % checkpoint_every == 0 or index+1 == len(order) or guarded:
            save(index+1)
            report('kernel_checkpoint', task=task, layer=index+1, total_layers=len(order),
                   states=len(states), terms=terms, guarded=guarded)
        if progress and ((index+1) % 5 == 0 or guarded or index+1 == len(order)):
            print('LAURENT', index+1, '/', len(order), 'states', len(states),
                  'terms', terms, 'seconds', round(time.monotonic()-started, 3), flush=True)
        if guarded:
            raise RuntimeError('Laurent state guard; complete frontier saved')
    if set(states)-{()}:
        raise ValueError('unclosed Laurent frontier')
    answer = multiply(states.get((), {}), decode(spec['factor']), prime)
    answer = multiply(answer, G.factor_loops(spec['loops']).d, prime)
    stats = {'peak_states': peak, 'final_terms': len(answer), 'layers': len(order),
             'symbolic_A': True, 'prime': prime, 'version': VERSION}
    if store:
        store.put(task, 'result', 0, {'polynomial': encode(answer), 'stats': stats})
    report('kernel_completed', task=task, **stats)
    return answer, stats


def to_legacy(poly):
    return F.P(sum(c*F.A**e*F.xx**a*F.xp**b*F.yy**d for (e, a, b, d), c in poly.items()))


if __name__ == '__main__':
    from le_geometry import peripheral, as_curve
    from trefoil_pipeline import DEFAULT_DB
    ap = argparse.ArgumentParser(description=__doc__)
    from computation_resources import add_resource_arguments, resources_from_args, resources
    add_resource_arguments(ap)
    ap.add_argument('--presentation', nargs=2, type=int, required=True)
    ap.add_argument('--migrate'); ap.add_argument('--max-states', type=int, default=None)
    ap.add_argument('--r3', type=int, default=0); ap.add_argument('--beam', type=int, default=1000)
    args = ap.parse_args()
    with resources(resources_from_args(args)):
        store = Store(DEFAULT_DB)
        curves = [as_curve(peripheral(*args.presentation, 0)[0])]
        spec, compilation = compile_diagram(curves, store, r3=args.r3, beam=args.beam)
        design = {'schema': VERSION+'-kernel', 'compilation': compilation, 'prime': None,
                  'migration_source': args.migrate}
        task = digest(design); store.put(task, 'input', 0, design)
        print('TASK', task, 'compilation', compilation, flush=True)
        if args.migrate and latest_frontier(store, task)[1] is None:
            print('MIGRATED layer', migrate(store, args.migrate, curves, spec, task), flush=True)
        if store.get(task, 'result', 0) is None:
            evaluate(spec, store, task, max_states=args.max_states, progress=True)
        print('COMPLETE', task, flush=True)
