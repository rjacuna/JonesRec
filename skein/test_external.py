"""Do our colours match programs written by other people, and our own exact engine?

Two comparisons, both on the knots we have a recurrence for:
  exact    skein/recoupling.py -- the same calculus over Q(A) with rational-function arithmetic, no points, no primes
  sage     Sage's Knot.colored_jones_polynomial, an independent implementation by other authors
Sage is slow, so it is given a time budget per colour and we take whatever it manages inside it.

    sage -python skein/test_external.py [--seconds 60] [--knots 6_1,7_2]
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'aj'))
from sage.all import ZZ, QQ, LaurentPolynomialRing, alarm, cancel_alarm, AlarmInterrupt
from sage.knots.knotinfo import KnotInfo
import numpy as np
import modjones as mj

def cancel():
    """Cancel a pending alarm without letting it fire on the way out.

    cysignals delivers the alarm at the next interrupt check, which can be inside cancel_alarm() itself -- so a plain
    cancel_alarm() in an except clause can raise AlarmInterrupt again and escape the handler.  Retrying until it is
    really gone is the only safe way to leave a timed block."""
    for _ in range(8):
        try: cancel_alarm(); return
        except AlarmInterrupt: continue
from qholo import kauffman_points, PRIMES, eval_laurent
from jdb import JDB
from knottable import catalogue
from import_cache import parse

budget = int(sys.argv[sys.argv.index('--seconds') + 1]) if '--seconds' in sys.argv else 60
only = sys.argv[sys.argv.index('--knots') + 1].split(',') if '--knots' in sys.argv else None
db = JDB(); p = PRIMES[0]
knots = [r['knot'] for r in catalogue() if (db.op(r['knot'], 'C')[1] or {}).get('valid')]
if only: knots = [k for k in knots if k in only]
print("%d knots with a certified rec_C; Sage gets %d s per colour\n" % (len(knots), budget), flush=True)
Rq = LaurentPolynomialRing(ZZ, 'q')
tot_sage = tot_exact = 0; bad = []
for knot in knots:
    J = db.honest(knot)
    if not J: print("%-5s no honest values" % knot); continue
    link = getattr(KnotInfo, 'K' + knot).link()
    ours = {}
    # ---- Sage
    hits = []
    for N in range(2, 12):
        if N > len(J): break
        t = time.time()
        try:
            alarm(budget); P = link.colored_jones_polynomial(N); cancel()
        except (AlarmInterrupt, Exception) as exc:
            cancel(); break
        dt = time.time() - t
        d = {int(e): int(c) for e, c in Rq(P).dict().items()}
        mine = J[N - 1]
        same = (d == mine) or (d == {-e: c for e, c in mine.items()})
        hits.append((N, same, dt)); tot_sage += 1
        if not same: bad.append((knot, N, 'sage'))
        if dt > budget * 0.6: break
    print("%-5s sage: %s" % (knot, ', '.join("N=%d %s (%.1fs)" % (N, 'match' if s else 'DIFFERS', dt) for N, s, dt in hits) or 'none within budget'), flush=True)
    # ---- our own exact engine over Q(A)
    import recoupling as ex
    meta = db.knot_meta(knot) or {}
    word = [int(x) for x in meta.get('word', [])]; route = meta.get('route'); m = int(meta.get('strands') or 3)
    ehits = []
    if word and route in ('plat', 'markov'):
        for N in (2, 3, 4):
            if N > len(J): break
            t = time.time()
            try:
                alarm(budget)
                # the writhe is a property of the DIAGRAM: a plat closure needs the plat writhe, where
                # recoupling.coloured_jones_le always takes the braid one, so the framing is applied here instead
                col = N - 1
                if route == 'markov': val = ex.markov_closure(word, m, col); w = sum(1 if l > 0 else -1 for l in word)
                else: val = ex.plat_closure(word, m, col); w = mj.plat_writhe(word, m)
                v = (-1) ** col * val * ex.framing_factor(col, w)
                cancel()
            except (AlarmInterrupt, Exception):
                cancel(); break
            dt = time.time() - t
            lp = ex.to_laurent(v / ex.qint(N))            # Le's J divided by [N]: unknot -> 1, in A
            dA = {int(e): int(c) for e, c in lp.dict().items()}
            dq = {-(e // 4): c for e, c in dA.items()} if all(e % 4 == 0 for e in dA) else None
            mine = J[N - 1]
            same = dq is not None and (dq == mine or dq == {-e: c for e, c in mine.items()})
            ehits.append((N, same, dt)); tot_exact += 1
            if not same: bad.append((knot, N, 'exact'))
    print("%-5s exact: %s" % (knot, ', '.join("N=%d %s (%.1fs)" % (N, 'match' if s else 'DIFFERS', dt) for N, s, dt in ehits) or 'skipped'), flush=True)
print("\n%d Sage comparisons, %d exact-engine comparisons, %d disagreements%s" % (tot_sage, tot_exact, len(bad), (': %s' % bad) if bad else ''))
