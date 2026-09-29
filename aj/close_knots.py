"""Close the catalogue: for every knot still missing a certified rec_C or Ahat, try the pointwise solver on the colours
already in the store, and only when the corner search comes back empty (or data-limited) extend the point sets to more
colours and try once more.  Colours are the expensive resource, so nothing is extended before an attempt is made.

    sage -python aj/close_knots.py [--only 8_6,9_13] [--extend 600] [--max-order 18] [--max-degree 34] [--procs 3]

Every result lands in the store (out/jonesrec.sqlite) through aj/qholo.py; this driver only sequences the attempts and
prints one line per knot."""
import os as _env   # cap BLAS threads BEFORE numpy loads: this driver calls the engine in-process, and
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    _env.environ.setdefault(_v, '1')   # OpenBLAS reads these once, at load, so a later setdefault is inert
import sys, os, time, argparse, subprocess, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'skein'))
import numpy as np
from jdb import JDB
from knottable import catalogue
import qholo

ap = argparse.ArgumentParser()
ap.add_argument('--only', default=''); ap.add_argument('--skip', default=''); ap.add_argument('--extend', type=int, default=0, help='colours to extend to after a failed attempt (0: never extend)')
ap.add_argument('--points', type=int, default=180); ap.add_argument('--primes', type=int, default=3); ap.add_argument('--procs', type=int, default=3)
ap.add_argument('--max-order', type=int, default=18); ap.add_argument('--max-degree', type=int, default=0); ap.add_argument('--max-crossings', type=int, default=9)
ap.add_argument('--min-colours', type=int, default=60, help='skip knots with fewer colours in the store than this')
a = ap.parse_args(); db = JDB(); rows = catalogue(a.max_crossings)
order = {'plat': 0, 'markov': 1, 'plat2b': 2}
rows.sort(key=lambda r: (order[r['route']], r['crossings'], r['knot']))

def run(cmd, pat):
    r = subprocess.run(['sage', '-python'] + cmd, capture_output=True, text=True, env=dict(os.environ, PYTHONUNBUFFERED='1'))
    log = r.stdout + r.stderr
    m = re.search(pat, log)
    return (m.group(0) if m else None), log

def colours(knot):
    st = qholo.points_status(knot, qholo.PRIMES[:a.primes])
    return min([v[0] for v in st.values() if v[1]] or [0])

for r in rows:
    knot = r['knot']
    if a.only and knot not in a.only.split(','): continue
    if a.skip and knot in a.skip.split(','): continue
    uC, aC = db.op(knot, 'C'); uA, aA = db.op(knot, 'A')
    haveC = bool(uC and aC.get('valid')); haveA = bool(uA and aA.get('valid'))
    if haveC and haveA: continue
    nc = colours(knot)
    if nc < a.min_colours: print("%-5s skipped: only %d colours in the store" % (knot, nc), flush=True); continue
    t0 = time.time(); note = []
    for attempt in (0, 1):
        if not haveC:
            res, log = run(['aj/qholo.py', 'recC', knot, '--nmax', str(nc), '--max-order', str(a.max_order),
                            '--max-degree', str(a.max_degree), '--procs', str(a.procs)]
                           + (['--grow', '--max-colours', str(a.extend)] if a.extend else []), r'rec_C\(%s\): .*' % knot)
            if res: haveC = True; note.append(res.split(';')[0])
            else:
                # the engine prints 'no rec_C with a one-dimensional kernel within order <= N'; the old
                # pattern required 'no rec_C within' and so never matched, discarding the one diagnostic
                # this driver exists to surface
                empty = re.search(r'no rec_C[^;]*', log); note.append((empty.group(0)[:60] + '...') if empty else 'rec_C failed')
                open('out/close_%s_recC.log' % knot, 'w').write(log)
        if haveC and not haveA:
            res, log = run(['aj/qholo.py', 'ahat', knot, '--margin-auto', '--procs', str(a.procs)], r'Ahat\(%s\): order.*' % knot)
            if res: haveA = True; note.append(res.split(';')[0])
            else: note.append('Ahat failed'); open('out/close_%s_ahat.log' % knot, 'w').write(log)
        if (haveC and haveA) or attempt or not a.extend or nc >= a.extend: break
        # the box was empty or data-limited at these colours: extend the point sets once, then retry
        t1 = time.time(); J, meta = qholo.load_J(knot); mmax = qholo.point_order(knot, a.extend, meta)
        for p in qholo.PRIMES[:a.primes]:
            qholo.J_at_points(knot, J, meta, p, qholo.kauffman_points(p, a.points, mmax, seed=1), a.extend, 1, chunk=a.points, verbose=False)
        nc = colours(knot); note.append('extended to %d colours (%.0fs)' % (nc, time.time() - t1))
    print("%-5s %-7s %s [%.0fs]" % (knot, r['route'], ' | '.join(note), time.time() - t0), flush=True)
    db.log(event='close', knot=knot, recC=haveC, recA=haveA, colours=int(nc), seconds=time.time() - t0)
