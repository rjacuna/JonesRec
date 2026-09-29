"""Sequential precompute of engine colours at points for every catalogue knot without a certified rec_C, one knot at a
time, everything in the store (out/jonesrec.sqlite): honest values to --honest (skein engine, exact, for the certificates),
then J at --points Kauffman points per prime for --primes primes up to --nmax colours.  Nothing is recomputed: points
and colours already in the store are reused and extended.  Order: two-bridge knots (plat, cheap) by crossing number,
then 3-braid knots (Markov, ~N^3 per colour), unsupported knots are listed and skipped.

    MJ_BACKEND=mlx sage -python aj/precompute_all.py --nmax 400 --points 180 --primes 3 [--only 8_5,9_16] [--dry-run]
"""
import os as _env   # cap BLAS threads BEFORE numpy loads: this driver calls the engine in-process, and
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    _env.environ.setdefault(_v, '1')   # OpenBLAS reads these once, at load, so a later setdefault is inert
import sys, os, json, time, argparse, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'skein'))
import numpy as np
from jdb import JDB
from knottable import catalogue, presentation
import qholo

ap = argparse.ArgumentParser(); ap.add_argument('--nmax', type=int, default=400); ap.add_argument('--points', type=int, default=180); ap.add_argument('--primes', type=int, default=3)
ap.add_argument('--honest', type=int, default=30); ap.add_argument('--only', default=''); ap.add_argument('--dry-run', action='store_true'); ap.add_argument('--max-crossings', type=int, default=9)
a = ap.parse_args(); db = JDB(); rows = catalogue(a.max_crossings)
order = {'plat': 0, 'markov': 1, 'plat2b': 2}
rows.sort(key=lambda r: (order[r['route']], r['crossings'], r['knot']))
todo = []
for r in rows:
    if a.only and r['knot'] not in a.only.split(','): continue
    uC, aC = db.op(r['knot'], 'C')
    if uC and aC.get('valid'): continue
    todo.append(r)
print("%d knots without a certified rec_C (%s)" % (len(todo), ', '.join('%s:%d' % (k, sum(1 for r in todo if r['route'] == k)) for k in ('plat', 'markov', 'plat2b'))), flush=True)
for r in todo:
    knot = r['knot']; word, strands, route, extra = presentation(knot, rows)
    st = qholo.points_status(knot, qholo.PRIMES[:a.primes]); NJ = len(db.honest(knot))
    print("%-5s %-11s honest N<=%d, points %s" % (knot, route, NJ, {p: v for p, v in st.items() if v[1]}), flush=True)
    if a.dry_run: continue
    t0 = time.time()
    if NJ < a.honest:                                       # honest values from the same presentation, via the engine's CLI
        tmp = 'out/ladder/%s_cjones.json' % knot
        if route == 'plat': cmd = ['sage', '-python', 'skein/modjones.py', '--bridge', '%d %d' % tuple(int(x) for x in str(r['two_bridge']).strip('[]').split(',')), '--crossings', str(r['crossings']), '--nmax', str(a.honest), '--jobs', '2', '--out', tmp]
        elif route == 'plat2b': cmd = ['sage', '-python', 'skein/modjones.py', '--plat2b', knot, '--crossings', str(max(r['crossings'], len(word))), '--nmax', str(a.honest), '--jobs', '2', '--out', tmp]
        else: cmd = ['sage', '-python', 'skein/modjones.py', '--braid', ' '.join(str(x) for x in word), '--strands', str(strands), '--crossings', str(r['crossings']), '--nmax', str(a.honest), '--jobs', '2', '--out', tmp]
        subprocess.run(cmd, check=True, capture_output=True, text=True)
        d = json.load(open(tmp)); from import_cache import parse
        db.set_knot_meta(knot, crossings=r['crossings'], route=route, word=word, strands=strands, source='knottable/KnotInfo', two_bridge=str(r['two_bridge'] or ''), braid_index=r['braid_index'], bridge_index=r['bridge_index'],
                         **({'plat_bottom': [x for pr in extra['bottom'] for x in pr], 'plat_top': [x for pr in extra['top'] for x in pr], 'writhe': extra['writhe']} if route == 'plat2b' else {}))
        for N in range(1, a.honest + 1):
            v = d['values'].get(str(N))
            if v is None: break
            db.put_honest(knot, N, parse(v['J_normalised_q']), source='skein engine', seconds=v.get('seconds'))
        NJ = len(db.honest(knot)); print("   honest values to N=%d (%.0fs)" % (NJ, time.time() - t0), flush=True)
    J, meta = qholo.load_J(knot); mmax = qholo.point_order(knot, a.nmax, meta)
    for p in qholo.PRIMES[:a.primes]:
        t1 = time.time(); pts = qholo.kauffman_points(p, a.points, mmax, seed=1)
        qholo.J_at_points(knot, J, meta, p, pts, a.nmax, 1, chunk=a.points, verbose=False)
        st = qholo.points_status(knot, [p])[p]
        print("   p=%d: %d points x %d colours in the store (%.0fs)" % (p, st[1], st[0], time.time() - t1), flush=True)
    db.log(event='precompute', knot=knot, nmax=a.nmax, points=a.points, primes=a.primes, seconds=time.time() - t0)
    print("   done in %.0fs" % (time.time() - t0), flush=True)
