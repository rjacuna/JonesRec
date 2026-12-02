"""The pipeline's resolver: one knot in every accepted notation lands on one canonical name, with the presentation
hints the engine needs; links, composites and nonsense are refused with a reason; SkeinA's A-polynomial from a supplied
diagram agrees with its table entry; the store's recorded presentation wins.  Runs under sage.

    sage -python aj/test_pipeline.py
"""
import sys, os, time, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, '..'))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(ROOT, 'skein'))
from pipeline import resolve, presentation_for, parse_spec

fails = []
def check(label, cond, detail=''):
    print("  %-28s %s  %s" % (label, 'ok' if cond else 'FAILED', detail))
    if not cond: fails.append(label)

t0 = time.time()
PD88 = '[[4,15,5,0],[0,5,1,6],[10,2,11,1],[2,12,3,11],[6,3,7,4],[14,8,15,7],[8,14,9,13],[12,10,13,9]]'
same = ['8_8', 'K8_8', 'K8a4', 'b(25,9)', '25/9', 'DT:hahCFHBGAED', 'DT:[6,12,16,4,14,2,10,8]', 'PD:' + PD88, PD88,
        'braid:[-1,-1,-1,-2,1,3,-2,3,3]', '[-1,-1,-1,-2,1,3,-2,3,3]']
ks = {}
for s in same:
    try: ks[s] = resolve(s)
    except Exception as e: fails.append(s); print("  %-28s FAILED  %s: %s" % (s[:28], type(e).__name__, e)); continue
check('11 notations of 8_8', all(k.name == '8_8' and k.crossings == 8 and k.two_bridge == (25, 9) and k.knotinfo is not None for k in ks.values()),
      ' '.join(sorted({k.name for k in ks.values()})))
mirrors = {s: k.mirror for s, k in ks.items()}
check('mirror flag is a bool', all(isinstance(m, bool) for m in mirrors.values()), 'spherogram 8_8 is %s KnotInfo\'s' % ('the mirror of' if mirrors.get('8_8') else 'the same as'))
check('b(25,9) is KnotInfo\'s chirality', mirrors.get('b(25,9)') is False and mirrors.get('K8a4') is False, str({s: m for s, m in mirrors.items() if s in ('8_8', 'b(25,9)', 'K8a4')}))

others = {'m004': ('4_1', 4), 'T(2,3)': ('3_1', 3), '4_1': ('4_1', 4), 'K11a1': ('11a_1', 11), '11a_1': ('11a_1', 11), 'K13n1': ('13n_1', 13), '8_19': ('8_19', 8)}
got = {}
for s, (nm, cr) in others.items():
    try: k = resolve(s); got[s] = (k.name, k.crossings)
    except Exception as e: got[s] = ('ERR %s' % e, None)
check('census, torus, HTW, KnotInfo 11+', all(got[s] == v for s, v in others.items()), str({s: got[s] for s in others if got[s] != others[s]}) or 'all as expected')
k = resolve('8_19'); check('8_19 is a 3-braid', k.braid is not None and max(abs(x) for x in k.braid) == 2 and k.two_bridge is None, str(k.braid))
k = resolve('K14n1'); check('beyond KnotInfo keeps its name', k.name == 'K14n1' and k.knotinfo is None and k.mirror is None and k.crossings == 14, repr(k))
k = resolve('8_8', name='eight_eight'); check('--name overrides', k.name == 'eight_eight')

for bad, why in (('L6a1', 'link'), ('L2a1', 'link'), ('nonsense_knot', 'cannot read'), ('b(24,9)', 'odd'), ('m125', 'cusps|S\\^3'), ('12_1', 'above 10')):
    try: resolve(bad); check('refuses %s' % bad, False, 'accepted')
    except ValueError as e:
        import re
        check('refuses %s' % bad, re.search(why, str(e)) is not None, str(e)[:70])
    except Exception as e: check('refuses %s' % bad, False, '%s: %s' % (type(e).__name__, e))

word, strands, route, extra = presentation_for(resolve('8_8'))
check('store presentation wins', route == 'plat' and strands == 4 and word, '%s %d %s' % (route, strands, word[:6]))
word, strands, route, extra = presentation_for(resolve('K14n1'))
check('unknown knot gets a bridge position', route == 'plat2b' and strands >= 4 and extra.get('bottom'), '%s strands %d, %d letters' % (route, strands, len(word)))

from knotcells import apoly, BIN
if os.path.exists(BIN):
    A_table = apoly('8_8'); A_own = apoly('8_8', pd=resolve('8_8').pd)
    check('SkeinA on a supplied diagram', A_table == A_own, 'degrees %s' % ((A_own.degree(A_own.parent().gens()[0]), A_own.degree(A_own.parent().gens()[1])),))
else: print("  SkeinA binary missing: the supplied-diagram check is skipped")

# Colour slicing (v1.7.1): two points extended over 16 workers are cut into colour ranges; the values must be the
# serial ones, for fresh points and for cached points grown further, on the 3-braid and the plat routes.  Each run gets
# its own temporary store, so nothing is read back from a cache and the permanent store is not touched.
import tempfile, numpy as np, jdb, qholo as qo
from hologuess._qhsolve import PRIMES
real, tmp, same = jdb.DEFAULT, tempfile.mkdtemp(prefix='jr-slices-'), []
for knot, n in (('8_10', 60), ('8_9', 60)):
    jdb.DEFAULT = real; J, meta = qo.load_J(knot)
    apts = qo.points_for(knot, PRIMES[0], 2, n + 20)[:2]; vals = {}
    # (8, 4.0): eight workers slice the colours; (8, 0.6): the memory cap (v1.7.3) leaves two of the eight
    for procs, budget in ((1, 4.0), (8, 4.0), (8, 0.6)):
        jdb.DEFAULT = os.path.join(tmp, '%s-%d-%s.sqlite' % (knot, procs, budget))
        vals[procs, budget] = [qo.J_at_points(knot, J, meta, PRIMES[0], apts, m, procs, verbose=False, mem_budget=budget)[1] for m in (n, n + 20)]
    same.append(all(np.array_equal(a, b) and np.array_equal(a, c) for a, b, c in zip(vals[1, 4.0], vals[8, 4.0], vals[8, 0.6]))
                and (vals[8, 4.0][1] >= 0).all())
jdb.DEFAULT = real
check('colour slices = serial', all(same), '8_10 (markov), 8_9 (plat), with and without the memory cap; %s' % qo.colour_slices(400, 500, 4))

# --stop-on-fail: a knot whose stage fails ends the queue; without the flag the queue moves on
import pipeline, contextlib, io
real_close, calls = pipeline.close, []
pipeline.close = lambda k, a: (calls.append(k.name), k.name != '8_8')[1]      # 8_8 "fails"
with contextlib.redirect_stdout(io.StringIO()):
    pipeline.main(['8_8', '8_9', '--stop-on-fail']); stopped = list(calls); calls.clear()
    pipeline.main(['8_8', '8_9']); moved_on = list(calls)
pipeline.close = real_close
check('--stop-on-fail', stopped == ['8_8'] and moved_on == ['8_8', '8_9'], 'with: %s, without: %s' % (stopped, moved_on))

r = subprocess.run(['sage', '-python', 'aj/pipeline.py', '8_8', '--dry-run'], cwd=ROOT, capture_output=True, text=True)
out = '\n'.join(l for l in (r.stdout + r.stderr).splitlines() if 'Warn' not in l)
check('dry run on a closed knot', r.returncode == 0 and out.count('done already') == 4 and 'aj     would run' in out, out.strip().splitlines()[-1][:60])

print("\n%s (%.0fs)" % ("all pipeline checks pass" if not fails else "FAILED: " + ', '.join(fails), time.time() - t0))
sys.exit(1 if fails else 0)
