"""Re-derive every certified operator from scratch and check it against the one on record.

    sage -python aj/regress_all.py                        # every knot with a certified rec_C or Ahat
    sage -python aj/regress_all.py --knots 6_1,7_5 --jobs 2 --procs 4
    sage -python aj/regress_all.py --kinds C --dry-run    # what would run, and what it costs

This is the regression the store makes possible: the colours at points are already there, so re-deriving an operator
costs only the solver and the certificates, not the engine.  Knots are independent, so they run several at a time;
each one also parallelises internally over point batches, which is what --procs controls.

A re-derived operator is accepted when it matches the stored one UP TO A UNIT -- an overall power of q and a sign.
That freedom is real rather than sloppiness: the minimal annihilator generates a left ideal and is unique only up to
a unit of the base field, and which representative comes out depends on the reference cell the extraction measures.
Anything else is a genuine regression.

The timing table it prints is the point as much as the pass or fail: it says what the next full re-derivation will
cost, on this machine or on a rented one, and which knots dominate it.
"""
import sys, os, json, time, argparse, subprocess, sqlite3
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'aj')); sys.path.insert(0, os.path.join(ROOT, 'skein'))

ap = argparse.ArgumentParser()
ap.add_argument('--knots', default='', help='comma-separated; default every knot with a certified operator')
ap.add_argument('--kinds', default='C,A', help='C (rec_C), A (Ahat), or both')
ap.add_argument('--jobs', type=int, default=2, help='knots re-derived at the same time')
ap.add_argument('--procs', type=int, default=4, help='worker processes inside one extraction')
ap.add_argument('--timeout', type=int, default=14400, help='seconds allowed per knot before it is recorded as timed out')
ap.add_argument('--dry-run', action='store_true')
a = ap.parse_args()
kinds = [k.strip().upper() for k in a.kinds.split(',') if k.strip()]


def stored():
    """The current certified operator per (knot, kind), straight from the append-only record."""
    from opstore import OpStore
    st = OpStore(); con = sqlite3.connect(st.path); con.row_factory = sqlite3.Row
    out = {}
    for r in con.execute("SELECT id, knot, kind, ord, deg, terms, valid, coeffs FROM ops WHERE valid=1 ORDER BY id"):
        out[(r['knot'], r['kind'])] = r
    return out


def same_up_to_unit(new, old, span=1200):
    """True when the two differ only by q^n and a sign."""
    if len(new) != len(old): return False
    if new == old: return True
    dn = min(e for _, _, e in new); do = min(e for _, _, e in old)
    for sg in (1, -1):
        if {(b, j, e - dn + do): sg * c for (b, j, e), c in new.items()} == old: return True
    return False


def run_one(knot):
    """rec_C then Ahat for one knot, each timed, each compared with the record."""
    res = {'knot': knot, 'steps': [], 'seconds': 0.0}
    for kind in kinds:
        cmd = (['aj/qholo.py', 'recC', knot, '--procs', str(a.procs)] if kind == 'C' else
               ['aj/qholo.py', 'ahat', knot, '--margin-auto', '--procs', str(a.procs)])
        t = time.time()
        try:
            r = subprocess.run(['sage', '-python'] + cmd, cwd=ROOT, capture_output=True, text=True, timeout=a.timeout)
            log = r.stdout + r.stderr; rc = r.returncode
        except subprocess.TimeoutExpired:
            res['steps'].append((kind, 'timeout', a.timeout, '')); res['seconds'] += a.timeout; continue
        dt = time.time() - t; res['seconds'] += dt
        path = 'out/qholo/%s_%s.json' % (knot, 'recC' if kind == 'C' else 'ahat')
        verdict, note = 'FAIL', ''
        try:
            d = json.load(open(os.path.join(ROOT, path)))
            u = {(b, j, e): c for b, j, e, c in (d['cells'] if kind == 'C' else d['coefficients'])}
            if not d.get('valid'): verdict, note = 'FAIL', 'certificate did not hold'
            else:
                old = REC.get((knot, kind))
                if old is None: verdict, note = 'new', '%d terms' % len(u)
                else:
                    o = {(b, j, e): c for b, j, e, c in json.loads(old['coeffs'])}
                    if u == o: verdict, note = 'ok', 'identical, %d terms' % len(u)
                    elif same_up_to_unit(u, o): verdict, note = 'ok', 'same up to a unit, %d terms' % len(u)
                    else: verdict, note = 'FAIL', 'differs: %d terms vs %d on record' % (len(u), old['terms'])
        except Exception as e:
            verdict, note = 'FAIL', 'no output (%s)' % (e if rc == 0 else 'exit %d' % rc)
        if verdict == 'FAIL':
            open(os.path.join(ROOT, 'out/regress_%s_%s.log' % (knot, kind)), 'w').write(log)
        res['steps'].append((kind, verdict, dt, note))
    return res


REC = stored()
knots = sorted({k for (k, kind) in REC if kind in kinds}) if not a.knots else [k.strip() for k in a.knots.split(',')]
print("regression: %d knots x %s, %d at a time, %d workers each\n" % (len(knots), '+'.join(kinds), a.jobs, a.procs), flush=True)
if a.dry_run:
    for k in knots:
        print("  %-5s %s" % (k, ', '.join("%s order %d degree %d %d terms" % (kind, REC[(k, kind)]['ord'], REC[(k, kind)]['deg'], REC[(k, kind)]['terms'])
                                          for kind in kinds if (k, kind) in REC)))
    sys.exit(0)

from concurrent.futures import ThreadPoolExecutor
t0 = time.time(); results = []
with ThreadPoolExecutor(a.jobs) as ex:
    for res in ex.map(run_one, knots):
        results.append(res)
        print("  %-5s %s  [%.0fs]" % (res['knot'], '  '.join("%s %s (%.0fs)%s" % (k, v, s, ' ' + n if n else '')
                                                             for k, v, s, n in res['steps']), res['seconds']), flush=True)
wall = time.time() - t0
cpu = sum(r['seconds'] for r in results)
fails = [(r['knot'], k) for r in results for k, v, _, _ in r['steps'] if v == 'FAIL' or v == 'timeout']
print("\n%-5s %10s   %s" % ('knot', 'seconds', 'slowest first'))
for r in sorted(results, key=lambda r: -r['seconds'])[:10]:
    print("%-5s %10.0f" % (r['knot'], r['seconds']))
print("\nwall %.0fs (%.2f h), work %.0fs (%.2f core-hours) over %d knots" % (wall, wall / 3600, cpu, cpu / 3600, len(results)))
print("%s" % ("all knots reproduce their certified operators" if not fails else
              "FAILED: " + ', '.join("%s %s" % f for f in fails)))
sys.exit(1 if fails else 0)
