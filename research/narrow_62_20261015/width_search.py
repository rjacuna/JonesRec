"""Geometry-only marked projection search for 6_2. Never evaluates U or V."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'twobridge'))
import graph_bracket as G
import relative_fusion as F
import u_laurent_engine as U
from le_geometry import peripheral, as_curve
from slide_geometry import slide
from k811_longitude_first_jet import basis
from skein_store import digest

HERE = Path(__file__).resolve().parent


def forbidden(*args, **kwargs):
    raise RuntimeError('A contraction was attempted in a width-only search')


for module, names in ((G, ('frontier', 'bracket')), (F, ('evaluate',)),
                       (U, ('evaluate',))):
    for name in names:
        setattr(module, name, forbidden)


def normalize(edges):
    labels = sorted({v for v, h in edges})
    ren = {v: i for i, v in enumerate(labels)}
    return {(ren[v], h): ((ren[u], k), w)
            for (v, h), ((u, k), w) in edges.items()}


def profile(edges, order):
    assert set(order) == {v for v, h in edges} and len(order) == len(set(order))
    done, cuts = set(), []
    for v in order:
        done.add(v)
        cuts.append(sum(u not in done for (w, h), ((u, k), z) in edges.items()
                        if w in done))
    return {'peak_cut': max(cuts, default=0), 'cut_area': sum(cuts),
            'crossings': len(order)}


def encode(edges):
    return [[v, h, u, k, *w] for (v, h), ((u, k), w) in sorted(edges.items())]


def decode(rows):
    return {(v, h): ((u, k), (a, b)) for v, h, u, k, a, b in rows}


def curves(name, power):
    points = (peripheral(11, 3, ('U', 'V').index(name))[0]
              if name in ('U', 'V') else slide(11, 3)[('left', 'right').index(name)])
    return [as_curve(points)] + basis(power)


def raw(name, power):
    cc = curves(name, power)
    edges, loops = G.from_curves(cc)
    metadata, loopcolors = F.component_metadata(cc, [1]*len(cc))
    edges, factor = F.simplify_uncolored(edges, metadata)
    return edges, loops, factor


def baseline():
    import snappy
    assert tuple(map(int, snappy.Link('6_2').exterior().is_two_bridge())) == (3, 11)
    result = {'knot': '6_2', 'presentation': [11, 3], 'rank': 6,
              'metric': 'peak crossing-graph edge cut', 'records': [],
              'skein_contraction_performed': False}
    for name in ('U', 'V', 'left', 'right'):
        for power in (0, 5):
            start = time.perf_counter()
            spec, task = U.compile_diagram(curves(name, power), store=None, r3=200, beam=50)
            edges = U.edges_of(spec)
            row = {'diagram': name, 'core_power': power, 'task': task,
                   'seconds': time.perf_counter()-start,
                   'original_crossings': spec['original_crossings'],
                   **profile(edges, spec['order']), 'spec': spec}
            result['records'].append(row)
            print(json.dumps({k: v for k, v in row.items() if k != 'spec'}), flush=True)
    target = HERE/'baseline.json'
    if target.exists(): raise FileExistsError(target)
    target.write_text(json.dumps(result, indent=2)+'\n')


def search(name, power, seeds, iterations, beam):
    base = json.loads((HERE/'baseline.json').read_text())
    reference = next(r for r in base['records'] if (r['diagram'], r['core_power']) == (name, power))
    start = time.perf_counter()
    initial, loops, factor = raw(name, power)
    records = []
    best = {'seed': 42, 'iterations': 200, 'beam': 50,
            **{k: reference[k] for k in ('peak_cut', 'cut_area', 'crossings')},
            'edges': reference['spec']['edges'], 'order': reference['spec']['order'],
            'factor': reference['spec']['factor'], 'loops': reference['spec']['loops']}
    for seed in range(seeds):
        e, extra = G.level_simplify(initial, iterations=iterations, seed=seed)
        e = normalize(e)
        order = G.crossing_order(e, beam_width=beam)
        measured = profile(e, order)
        row = {'seed': seed, 'iterations': iterations, 'beam': beam, **measured,
               'graph_sha256': digest(G.canonical(e)), 'seconds_since_start': time.perf_counter()-start}
        records.append(row)
        if (row['peak_cut'], row['cut_area'], row['crossings']) < (best['peak_cut'], best['cut_area'], best['crossings']):
            best = dict(row, edges=encode(e), order=order,
                        factor=U.encode((factor*extra).d), loops=loops)
            print('BEST', json.dumps(row), flush=True)
        if (seed+1) % 8 == 0:
            print('PROGRESS', name, power, seed+1, 'best cut', best['peak_cut'], flush=True)
    result = {'knot': '6_2', 'diagram': name, 'core_power': power,
              'baseline': {k: reference[k] for k in ('peak_cut', 'cut_area', 'crossings')},
              'best': best, 'records': records,
              'strict_width_reduction': best['peak_cut'] < reference['peak_cut'],
              'seconds': time.perf_counter()-start,
              'skein_contraction_performed': False,
              'scope': 'marked R1/R2/R3 projection changes; winding and framing factors retained'}
    target = HERE/f'search_{name}_{power}_{seeds}_{iterations}_{beam}.json'
    if target.exists(): raise FileExistsError(target)
    target.write_text(json.dumps(result, indent=2)+'\n')
    print('DONE', json.dumps({k:v for k,v in result.items() if k not in ('best','records')}), flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('stage', choices=('baseline', 'search'))
    ap.add_argument('--diagram', choices=('U','V','left','right'), default='U')
    ap.add_argument('--power', type=int, default=0)
    ap.add_argument('--seeds', type=int, default=64)
    ap.add_argument('--iterations', type=int, default=200)
    ap.add_argument('--beam', type=int, default=50)
    args = ap.parse_args()
    if args.stage == 'baseline': baseline()
    else: search(args.diagram,args.power,args.seeds,args.iterations,args.beam)
