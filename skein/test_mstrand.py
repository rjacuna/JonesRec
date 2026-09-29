"""The point filter of skein/modjones.py for closures with any number of bridges, and the one-bridge plat.

  filter      generic_K(N, b) = max(3N+3, 4n+2, (b+1)n+2); for b <= 3 it is the filter used before b was an argument
              (so no stored 3-strand, 4-plat or 6-plat run changes a point), it grows with b and contains Lean's
              EngineGeneric order 3n+1; closure_bridges gives the b of each route, and residue_values filters with it
  genericity  the largest quantum integer [k] plat_closure_general touches (every ModPoints.qint call: the factorial
              tables, Delta, theta, the 6j families) is at most generic_K(n+1, b) for b = 2..5 and n <= 5, on words
              using every generator with adjacent and with nested cups and caps; at p = 7681 the old filter admits
              points with [16] = 0 or [20] = 0 for 8_1 as the nested 10-plat at N = 4, where the engine touches [20]
              and raises, and the new one does not
  one-bridge  plat_closure_general with b = 1 (one cup, one cap: the unknot) gives Delta_n for the empty word, a twist
              per kink, and agrees with the 4-plat with a split circle; other pairings and letters are refused

    sage -python skein/test_mstrand.py
"""
import sys, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'skein'))
import modjones as mj

fails = []
def check(name, ok, detail=''):
    print('  %-60s %s%s' % (name, 'ok' if ok else 'FAILED', (' ' + detail) if detail else ''), flush=True)
    if not ok: fails.append(name)


def adjacent(b): return [[2 * i + 1, 2 * i + 2] for i in range(b)]
def nested(b): return [[i, 2 * b + 1 - i] for i in range(1, b + 1)]
def all_letters(b): return list(range(1, 2 * b)) + [-x for x in range(1, 2 * b)]


def max_qint_touched(fn):
    """(result of fn(), the largest k of any ModPoints.qint(k) call made while it ran)."""
    mx = [0]; real = mj.ModPoints.qint
    def qint(self, k):
        mx[0] = max(mx[0], abs(k)); return real(self, k)
    mj.ModPoints.qint = qint
    try: out = fn()
    finally: mj.ModPoints.qint = real
    return out, mx[0]


def test_filter():
    old = lambda N: max(3 * N + 3, 4 * (N - 1) + 2)
    check('generic_K(N, b) = max(3N+3, 4n+2, (b+1)n+2)',
          all(mj.generic_K(N, b) == max(3 * N + 3, 4 * (N - 1) + 2, (b + 1) * (N - 1) + 2) for N in range(1, 300) for b in range(1, 12)))
    check('b <= 3 (and the default b = 3): the filter before b', all(mj.generic_K(N, b) == old(N) and mj.generic_K(N) == old(N)
                                                                    for N in range(1, 300) for b in (1, 2, 3)))
    check('generic_K grows with b and contains 3n+1', all(mj.generic_K(N, b) <= mj.generic_K(N, b + 1)
                                                         and mj.generic_K(N, b) >= mj.lean_generic_K(N - 1)
                                                         for N in range(1, 200) for b in range(1, 12)))
    check('closure_bridges: 4-plat 2, 2b-plat m//2, m-strand Markov m',
          mj.closure_bridges('plat', 4) == 2 and mj.closure_bridges('plat2b', 6) == 3 and mj.closure_bridges('plat2b', 10) == 5
          and mj.closure_bridges('markov', 3) == 3 and mj.closure_bridges('markov', 2) == 2)
    # every route filters its points with its own b
    seen = []; real = mj.points_for_prime
    def spy(pi, N, count, seed, K=None, b=3):
        seen.append(b); return real(pi, N, count, seed, K=K, b=b)
    W61 = [1, 1, 2, -1, -3, 2, -3]                       # 6_1 on 4 strands, as the nested 8-plat (b = 4)
    runs = [('markov 3 strands', [1, -2, 1, -2], 3, 'markov', None, 3),
            ('markov 2 strands', [1, 1, 1], 2, 'markov', None, 2),
            ('4-plat', mj.plat_word(mj.cont_frac_odd(*mj.BRIDGE['4_1'])), 4, 'plat', None, 2),
            ('8-plat', W61, 8, 'plat2b', {'bottom': nested(4), 'top': nested(4), 'writhe': -1}, 4),
            ('2-plat', [1, 1], 2, 'plat2b', {'bottom': [[1, 2]], 'top': [[1, 2]], 'writhe': -2}, 1)]
    mj.points_for_prime = spy
    try:
        for name, w, m, route, pres, b in runs:
            del seen[:]
            mj.residue_values(w, m, 3, route, mj.PRIMES[0], 6, 1, 4096, True, pres)
            check('residue_values filters %s with b = %d' % (name, b), seen == [b], str(seen))
    finally: mj.points_for_prime = real


def test_genericity():
    p = mj.PRIMES[0]; bad = []; tight = total = 0
    for b in range(2, 6):
        for n in range(0, 6):
            N = n + 1; K = mj.generic_K(N, b)
            pts = mj.points_for_prime(p, N, 2, 1, b=b)
            for pairing in (adjacent(b), nested(b)):
                mp = mj.ModPoints(p, pts)             # fresh caches: a cached table would hide the second pairing's calls
                _, k = max_qint_touched(lambda: mj.plat_closure_general(mp, all_letters(b), b, n, pairing, pairing))
                total += 1; tight += k == (b + 1) * n + 2
                if k > K: bad.append((b, n, k, K))
    check('largest [k] touched <= generic_K(n+1, b), b = 2..5, n <= 5', not bad,
          str(bad) if bad else '%d cases, (b+1)n+2 attained in %d' % (total, tight))
    # the case the old filter missed: 8_1 as the nested 10-plat (b = 5) at N = 4 touches [20]; the old filter
    # max(3N+3, 4n+2) = 15 lets through q of order 16 and 20 (p = 7681, p - 1 = 2^9 3 5), and there the engine raises
    p = 7681; N = 4; n = N - 1; b = 5; W81 = [1, 1, 2, -1, 2, 3, -2, -4, 3, -4]
    def order(a):
        x = pow(a, p - 5, p); y, k = x, 1
        while y != 1: y, k = y * x % p, k + 1
        return k
    old_K = max(3 * N + 3, 4 * n + 2); new_K = mj.generic_K(N, b)
    gap = [a for a in range(2, p - 1) if pow(a, 4, p) != 1 and old_K < order(a) <= new_K]
    check('p=7681, N=4, b=5: the old filter (15) admits q of order 16, 20', new_K == 20 and {order(a) for a in gap} == {16, 20})
    new_pts = mj.points_for_prime(p, N, 600, 1, b=b)
    check('p=7681, N=4, b=5: generic_K(N, 5) = 20 excludes them', not any(old_K < order(a) <= new_K for a in new_pts))
    mp = mj.ModPoints(p, gap[:8])
    try: mj.plat_closure_general(mp, W81, b, n, nested(b), nested(b)); raised = False
    except ZeroDivisionError: raised = True
    mp = mj.ModPoints(p, new_pts[:8])
    _, k = max_qint_touched(lambda: mj.plat_closure_general(mp, W81, b, n, nested(b), nested(b)))
    check('p=7681, N=4, b=5: the engine raises there, touches [20]', raised and k == 20, 'k = %d' % k)


def test_one_bridge():
    p = mj.PRIMES[0]; ok_empty = ok_kink = ok_split = True
    for n in range(0, 8):
        mp = mj.ModPoints(p, mj.points_for_prime(p, n + 1, 4, 1, b=1))
        D = mp.Delta(n) % p
        ok_empty &= bool((mj.plat_closure_general(mp, [], 1, n, [[1, 2]], [[2, 1]]) == D).all())
        ok_empty &= bool((mj.plat_closure_general(mp, [], 1, n) == D).all())
        for w in ([1], [-1], [1, 1, -1, 1], [-1, -1, -1]):
            v = mj.plat_closure_general(mp, w, 1, n)
            t = D
            for l in w: t = mp.mul(t, mp.twist(n, n, 0, 1 if l > 0 else -1))
            ok_kink &= bool((v == t).all())
            # the same kinked unknot beside a split circle, as a 4-plat: Delta_n times as much
            ok_split &= bool((mp.mul(v, D) == mj.plat_closure_general(mp, w, 2, n)).all())
    check('b = 1, empty word: Delta_n (n = 0..7)', ok_empty)
    check('b = 1: one twist of (n, n; 0) per kink', ok_kink)
    check('b = 1 kinked unknot x Delta_n = the 4-plat with a split circle', ok_split)
    mp = mj.ModPoints(p, mj.points_for_prime(p, 3, 2, 1, b=1))
    def raises(f):
        try: f(); return False
        except ValueError: return True
    check('b = 1 refuses a letter 2 and a pairing other than (1, 2)',
          raises(lambda: mj.plat_closure_general(mp, [2], 1, 2)) and raises(lambda: mj.plat_closure_general(mp, [], 1, 2, [[1, 3]], [[1, 2]])))


if __name__ == '__main__':
    print('filter:'); test_filter()
    print('genericity:'); test_genericity()
    print('one-bridge:'); test_one_bridge()
    print('\n%s' % ('all m-strand checks pass' if not fails else 'FAILED: ' + ', '.join(fails)))
    sys.exit(1 if fails else 0)
