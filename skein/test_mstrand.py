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
  converter   Markov closures on m strands as nested 2m-plats (markov_to_plat), random words for m = 1..6: the nested
              plat is a knot exactly when is_knot_word_m holds (its components are the cycles of the permutation),
              its writhe (plat_writhe_general) is the exponent sum, its all-A / all-B circle counts are those of the
              Markov closure (sAM, sBM), le_window_m is the first window and is le_window_a at m = 3, is_knot_word_m is
              is_knot_word3 at m = 3; crossing or partial pairings, out-of-range letters and [2, 2] on 4 strands are
              refused; the CLI refuses a letter outside 1..m-1 and --certify on a link word on 4 strands, and records
              the presentation and the closure engine of a 4-strand run
  engines     the sparse plat engine (recurrence and direct 6j families) equals the dense plat_closure_general bit
              for bit, and on nested 6-plats also the 3-strand Markov engine: 4_1, 8_5, 5_2 (nested 6-plats), 6_1
              (nested 8-plat), 8_1 (nested 10-plat), 9_42 (its 6-plat), the 4-plat of 4_1, all letters on 6 strands,
              at a 31-bit prime and at p = 7681; its admissible sequences are the admissible cells of the dense tensor;
              splitting the points into batches changes nothing; closure_values on 1 and 2 strands equals the old
              closures; the auto engine is sparse for b >= 3
  sparse-gen  the largest [k] the sparse engine touches (both 6j modes) is at most generic_K(n+1, b), b = 2..5, n <= 5
  stored      every stored colour of a Markov run lies in Le's centred window of the nested plat (le_window_m), which
              is le_window_a's; braids on 2, 4 and 5 strands reproduce the stored 3_1, 6_1, 7_2, 9_42 and 8_1 runs
              (6_1, 9_42, 8_1 mirrored: the KnotInfo word is the other chirality) on that window, through
              coloured_jones_mod and point by point through jones_at_points (aj/qholo's generator)
  mirrors     the negated word gives P(1/q): the 3-strand engine (8_5), the 4-plat (4_1), the 6-plat (9_42), braids
              on 2, 4 and 5 strands (3_1, 6_1, 8_1)
  aj filter   aj/qholo.point_order is max(3 nmax + 4, generic_K(nmax, b)) with b from the knot's route
  window-lean the m-strand mirrors against the Lean definitions on the fixed words x colours of
              Recon/CheckMStrand.lean (run with `lean` and LEAN_PATH, as test_sharp.py test_window_lean; needs the library
              built; --skip-lean skips it): Valid and IsKnotWordM (is_knot_word_m, is_plat_knot of the nested plat), sAM /
              sBM (sAM, sBM and sAM_plat), Engine.writhe (closure_writhe, plat_writhe_general), leLoM / leHiM / qLoM / qHiM
              (le_window_m, le_window_q), jonesRadiusM (crude_window_q with m), platGenOrder (lean_generic_K with b = m;
              generic_K(n+1, m) is at least it), Nat.log2 (2 * jonesCoeffBoundCrudeM) and Nat.log2 (2 * jonesCoeffBoundLinM)
              (lean_coeff_bound with m); words on 1..6 strands (3_1, 4_1, the stored 8_5, 6_1, 8_1, 10_1, the empty word,
              a link word, a word with s s^-1, a letter out of range), n in {0, 1, 2, 5, 9, 19}
  certify-m   --certify on m != 3 strands (and on 3 with --nested): the nested plat on the sparse engine with the direct
              6j families, Le's window [qLoM, qHiM], the bound jonesCoeffBoundLinM, primes until prod p > 2B, the
              all-points and lift checks, generic_K >= platGenOrder m n, cert_theorem pipeline_sound_sharpM (Recon/
              SharpSoundM.lean).  certificate(nested=True) and engine_pinned(nested=True) condition by condition; the
              per-run Lean check (lean_check_run with m: Valid, IsKnotWordM, qLoM / qHiM, primes, distinctness,
              2 jonesCoeffBoundLinM < prod p, naming pipeline_sound_sharpM): the genuine cases prove, a wrong window,
              too few primes, a link word and a letter out of range fail; end to end 3_1 as a 2-braid (N <= 6), 6_1 as
              a 4-braid (N <= 4) and 4_1 as the 3-braid [1, -2, 1, -2] with --nested (N <= 5) certify, Lean-checked, and
              equal the stored runs up to the recorded chirality (4_1 also equals its 3-strand certified run); the
              engine that ran is the sparse plat engine with direct families at every call; refused: a link word, the
              recurrence 6j families (MJ_PLAT_SIXJ=fast), a non-numpy backend, one strand; a failing Lean check leaves
              the colour uncertified (needs the Lean toolchain and the built library; --skip-lean skips it)

    sage -python skein/test_mstrand.py [--skip-lean]
"""
import sys, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'skein'))
import numpy as np
import modjones as mj

fails = []
from bridgepres import bundled_presentations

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


def parse_q(s):
    """A stored J_normalised_q string as {exponent: coefficient}."""
    out = {}
    for t in s.split(' + '):
        if '*q^' in t: c, e = t.split('*q^'); out[int(e)] = int(c)
        else: out[0] = int(t)
    return out


def mirror_q(P): return {-e: c for e, c in P.items()}


def exponent_sum(w): return sum(1 if l > 0 else -1 for l in w)


def perm_cycles(w, m):
    perm = mj.word_perm_m(w, m); seen = set(); c = 0
    for i in range(m):
        if i in seen: continue
        c += 1; j = i
        while j not in seen: seen.add(j); j = perm[j]
    return c


def test_converter():
    import random, subprocess, json, tempfile
    rng = random.Random(20260929); ok_knot = ok_wr = ok_circ = ok_comp = ok_win = True; knots = total = 0
    for m in range(1, 7):
        for _ in range(60):
            w = [rng.choice([1, -1]) * rng.randint(1, m - 1) for _ in range(rng.randint(0, 12))] if m > 1 else []
            P = mj.markov_to_plat(w, m); L = 2 * m; bot, top = P['bottom'], P['top']
            total += 1; knots += mj.is_knot_word_m(w, m)
            ok_knot &= mj.is_plat_knot(w, bot, top, L) == mj.is_knot_word_m(w, m)
            ok_comp &= mj.plat_traverse(w, bot, top, L)[0] == perm_cycles(w, m)
            ok_wr &= mj.plat_writhe_general(w, bot, top, L) == exponent_sum(w) == P['writhe']
            ok_circ &= (mj.sAM(w, m) == mj.sAM_plat(w, m, True) == mj.state_circles(w, m, 'markov', True)
                        and mj.sBM(w, m) == mj.sAM_plat(w, m, False) == mj.state_circles(w, m, 'markov', False))
            for n in (0, 1, 2, 5):
                wr = exponent_sum(w)
                ok_win &= mj.first_window_a(w, m, 'markov', n, wr) == mj.le_window_m(w, m, n, wr)
                if m == 3: ok_win &= mj.le_window_m(w, 3, n, wr) == mj.le_window_a(w, 3, 'markov', n, wr)
    check('nested plat is a knot iff is_knot_word_m (m = 1..6)', ok_knot, '%d words, %d knots' % (total, knots))
    check('nested plat components = cycles of the permutation', ok_comp)
    check('nested plat writhe = exponent sum (plat_writhe_general)', ok_wr)
    check('sAM, sBM (Markov closure) = the nested plat circle counts', ok_circ)
    # the values lean/JonesRec/Recon/Le/StatesM.lean decides for its sAM (k + 1 = m strands)
    lean = [([], 1, 1, 1), ([], 4, 4, 4), ([1, 2, 1, 2], 3, 3, 1), ([1, -2, 3], 4, 3, 2), ([1, -2, 3, -4, 1, -2, 3, -4], 5, 5, 5)]
    check('sAM, sBM = the values StatesM.lean decides', all(mj.sAM(w, m) == a and mj.sBM(w, m) == b for w, m, a, b in lean))
    check('le_window_m is the first window, = le_window_a at m = 3', ok_win)
    ok3 = True
    for _ in range(300):
        w = [rng.choice([1, -1, 2, -2]) for _ in range(rng.randint(0, 9))]
        ok3 &= mj.is_knot_word_m(w, 3) == mj.is_knot_word3(w)
    check('is_knot_word_m(w, 3) = is_knot_word3(w)', ok3)
    def raises(f):
        try: f(); return False
        except ValueError: return True
    std = [[1, 2], [3, 4]]
    check('refused: crossing pairing, partial pairing, letter out of range',
          not mj.is_plat_knot([2, 2, -1, 2], [[1, 3], [2, 4]], std, 4) and not mj.is_plat_knot([2, 2, -1, 2], [[1, 2]], std, 4)
          and not mj.is_plat_knot([4], std, std, 4) and mj.is_plat_knot([2, 2, -1, 2], std, std, 4)
          and raises(lambda: mj.markov_to_plat([1, 4], 4)) and raises(lambda: mj.markov_to_plat([0], 3)))
    check('refused: [2, 2] on 4 strands (Markov: 4 components; 4-plat: the Hopf link)',
          not mj.is_knot_word_m([2, 2], 4) and perm_cycles([2, 2], 4) == 4
          and mj.plat_traverse([2, 2], nested(4), nested(4), 8)[0] == 4
          and not mj.is_plat_knot([2, 2], std, std, 4) and mj.plat_traverse([2, 2], std, std, 4)[0] == 2)
    # the command line: letters outside 1..m-1 and --certify at m != 3 are refused; an m-strand run records its presentation
    exe = [sys.executable, os.path.join(ROOT, 'skein', 'modjones.py')]
    r1 = subprocess.run(exe + ['--braid', '1 1 5', '--strands', '4', '--nmax', '2'], capture_output=True, text=True)
    r2 = subprocess.run(exe + ['--braid', '1 1 2 -3', '--strands', '4', '--nmax', '2', '--certify'], capture_output=True, text=True)
    check('CLI refuses a letter outside 1..m-1 and --certify on a 4-strand link word',
          r1.returncode == 2 and 'letters in 1..3' in r1.stderr and r2.returncode == 2 and 'IsKnotWordM' in r2.stderr)
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'r.json')
        r3 = subprocess.run(exe + ['--braid', '1 1 2 -1 -3 2 -3', '--strands', '4', '--nmax', '3', '--out', out], capture_output=True, text=True)
        rec = json.load(open(out)) if r3.returncode == 0 else {}
    pres = rec.get('presentation', {}); e3 = rec.get('values', {}).get('3', {})
    check('CLI 4-strand run: nested 8-plat recorded, sparse engine, generic_K(N, 4)',
          r3.returncode == 0 and pres.get('L') == 8 and pres.get('bottom') == nested(4) and pres.get('knot') is True
          and pres.get('writhe') == 1 and pres.get('bridges') == 4 and e3.get('generic_K') == mj.generic_K(3, 4)
          and 'plat_closure_sparse' in e3.get('engine', {}).get('closure', '') and rec.get('plat') is None,
          '' if r3.returncode == 0 else r3.stderr[-300:])


def test_engines():
    import json
    bp = bundled_presentations()['9_42']
    cases = [('4_1 nested 6-plat', [1, -2, 1, -2], 3, nested(3), nested(3), 6, True),
             ('8_5 nested 6-plat', [-1, 2, 2, 2, -1, 2, 2, 2], 3, nested(3), nested(3), 6, True),
             ('5_2 nested 6-plat', [1, 1, 1, 2, -1, 2], 3, nested(3), nested(3), 5, True),
             ('6_1 nested 8-plat', [1, 1, 2, -1, -3, 2, -3], 4, nested(4), nested(4), 5, False),
             ('8_1 nested 10-plat', [1, 1, 2, -1, 2, 3, -2, -4, 3, -4], 5, nested(5), nested(5), 3, False),
             ('9_42 6-plat', bp[0], 3, bp[1], bp[2], 5, False),
             ('4_1 4-plat', [2, 2, -1, 2], 2, adjacent(2), adjacent(2), 6, False),
             ('all letters, 6 strands', all_letters(3), 3, adjacent(3), nested(3), 4, False)]
    for name, w, b, bot, top, nmax, markov in cases:
        ok = True; nm = 0
        for p, count in ((mj.PRIMES[0], 48), (7681, 12)):
            for n in range(0, nmax + 1):
                pts = mj.points_for_prime(p, n + 1, count, 1, b=b)
                d = mj.plat_closure_general(mj.ModPoints(p, pts), w, b, n, bot, top)
                s = mj.plat_closure_sparse(mj.ModPoints(p, pts), w, b, n, bot, top, direct=False)
                r = mj.plat_closure_sparse(mj.ModPoints(p, pts), w, b, n, bot, top, direct=True)
                ok &= bool((d == s).all() and (d == r).all())
                if markov:
                    ok &= bool((mj.markov_closure_fast(mj.ModPoints(p, pts), w, n) == s).all()); nm += 1
        check('%s: sparse = direct = dense%s' % (name, ' = markov3' if markov else ''), ok,
              'N <= %d, p = 2^31-1 and 7681' % (nmax + 1))
    # point batching inside the sparse engine
    old = mj.PLAT_STATE_ENTRIES; p = mj.PRIMES[0]; n = 3; w = [1, 1, 2, -1, -3, 2, -3]
    pts = mj.points_for_prime(p, n + 1, 40, 1, b=4)
    whole = mj.plat_closure_sparse(mj.ModPoints(p, pts), w, 4, n, nested(4), nested(4))
    try:
        mj.PLAT_STATE_ENTRIES = len(mj.admissible_sequences(n, 8)) * 7        # batches of 7 points
        split = mj.plat_closure_sparse(mj.ModPoints(p, pts), w, 4, n, nested(4), nested(4))
    finally: mj.PLAT_STATE_ENTRIES = old
    check('sparse engine split into point batches: same values', bool((whole == split).all()))
    # the admissible sequences are exactly the admissible cells of the dense tensor
    import itertools
    ok = True
    for b in (2, 3, 4):
        for n in range(0, 5):
            L = 2 * b; axes = mj.comb_axes(n, L); S = mj.admissible_sequences(n, L)
            lab = lambda c, k: 0 if k in (-1, L - 1) else (n if k in (0, L - 2) else c[k - 1])
            dense = [c for c in itertools.product(*axes) if all(mj.adm(lab(c, k - 1), n, lab(c, k)) for k in range(0, L))]
            ok &= [tuple(int(x) for x in r) for r in S] == dense
    check('admissible_sequences = the admissible cells of the dense tensor (b = 2..4, n <= 4)', ok)
    # closure_values on 1 and 2 strands: the nested plat against the old Markov closures
    ok = True
    for n in range(0, 6):
        mp = mj.ModPoints(p, mj.points_for_prime(p, n + 1, 16, 1, b=2))
        for w in ([], [1], [1, 1, 1], [-1, 1, -1, -1, -1]):
            ok &= bool((mj.closure_values(mp, w, 2, 'markov', n) == mj.markov_closure_mod(mp, w, 2, n)).all())
        ok &= bool((mj.closure_values(mp, [], 1, 'markov', n) == mj.markov_closure_mod(mp, [], 1, n)).all())
    check('closure_values on 1 and 2 strands (nested plat) = the old 1-, 2-strand closures', ok)
    check('the auto plat engine is sparse for b >= 3, dense for b = 2',
          all(mj.plat_engine_for(n, b) == 'sparse' for b in (3, 4, 5, 6) for n in (0, 5, 20))
          and all(mj.plat_engine_for(n, 2) == 'dense' for n in (0, 5, 20)))


def test_sparse_genericity():
    p = mj.PRIMES[0]; bad = []; total = 0
    for b in range(2, 6):
        for n in range(0, 6):
            N = n + 1; K = mj.generic_K(N, b)
            pts = mj.points_for_prime(p, N, 2, 1, b=b)
            for pairing in (adjacent(b), nested(b)):
                for direct in (False, True):
                    mp = mj.ModPoints(p, pts)
                    _, k = max_qint_touched(lambda: mj.plat_closure_sparse(mp, all_letters(b), b, n, pairing, pairing, direct))
                    total += 1
                    if k > K: bad.append((b, n, direct, k, K))
    check('sparse engine: largest [k] touched <= generic_K(n+1, b), b = 2..5, n <= 5', not bad,
          str(bad) if bad else '%d cases, both 6j modes' % total)


STORED_MARKOV = ['skein/fixtures/3_1_cjones.json', 'skein/fixtures/8_20_cjones.json', 'skein/fixtures/8_5_cjones.json',
                 'skein/fixtures/ladder_8_10_cjones.json']
# (knot, word, strands, stored file, colours to recompute, stored chirality: 'same' or 'mirror' of the word's closure)
BRAIDS_M = [('3_1', [1, 1, 1], 2, 'skein/fixtures/3_1_cjones.json', 10, 'same'),
            ('6_1', [1, 1, 2, -1, -3, 2, -3], 4, 'skein/fixtures/6_1_cjones.json', 5, 'mirror'),
            ('7_2', [1, 1, 1, 2, -1, 2, 3, -2, 3], 4, 'skein/fixtures/7_2_cjones.json', 4, 'same'),
            ('9_42', [-1, -1, -1, 2, 1, 1, -3, 2, -3], 4, 'skein/fixtures/ladder_9_42_cjones.json', 4, 'mirror'),
            ('8_1', [1, 1, 2, -1, 2, 3, -2, -4, 3, -4], 5, 'skein/fixtures/8_1_cjones.json', 4, 'mirror')]


def test_stored():
    import json
    tot = inside = ends = 0; bad = []
    for f in STORED_MARKOV:
        d = json.load(open(os.path.join(ROOT, f))); w = d['word']; m = d['strands']; wr = exponent_sum(w)
        assert d['route'] == 'markov' and mj.is_knot_word_m(w, m)
        for N, v in d['values'].items():
            n = int(N) - 1; P = parse_q(v['J_normalised_q'])
            lo, hi = mj.le_window_q(*mj.le_window_m(w, m, n, wr))
            tot += 1
            if (lo, hi) != mj.le_window_q(*mj.le_window_a(w, m, 'markov', n, wr)): bad.append((f, N, 'window'))
            if lo <= min(P) and max(P) <= hi: inside += 1
            else: bad.append((f, N, (min(P), max(P)), (lo, hi)))
            ends += min(P) == lo and max(P) == hi
    check("stored Markov colours inside le_window_m (= le_window_a)", not bad and tot == inside,
          '%d colours in %d files, both ends attained in %d' % (tot, len(STORED_MARKOV), ends) if not bad else str(bad[:5]))
    for knot, w, m, f, Nmax, chir in BRAIDS_M:
        d = json.load(open(os.path.join(ROOT, f)))['values']; ok = True; wr = exponent_sum(w)
        for N in range(1, Nmax + 1):
            n = N - 1; lo, hi = mj.le_window_q(*mj.first_window_a(w, m, 'markov', n, wr))
            out = mj.coloured_jones_mod(w, m, n, 'markov', mj.PRIMES, lo, hi)
            if out is None: ok = False; break
            P = out[0]; S = parse_q(d[str(N)]['J_normalised_q'])
            ok &= S == (P if chir == 'same' else mirror_q(P))
        # aj/qholo's pointwise generator on the same route: the stored polynomial at q = a^-4
        p = mj.PRIMES[1]; apts = np.array(mj.points_for_prime(p, 4, 24, 3, b=mj.closure_bridges('markov', m)), dtype=np.int64)
        J = mj.jones_at_points(w, m, 'markov', p, apts, 4)
        for N in range(1, 5):
            S = parse_q(d[str(N)]['J_normalised_q'])
            if chir == 'mirror': S = mirror_q(S)
            for i, a in enumerate(apts):
                q = pow(int(a), p - 5, p)
                ok &= int(J[N - 1, i]) == sum(c * pow(q, e % (p - 1), p) for e, c in S.items()) % p
        check('%s as a braid on %d strands = the stored run%s, N <= %d (le_window_m; jones_at_points N <= 4)'
              % (knot, m, '' if chir == 'same' else ' mirrored', Nmax), ok)


def test_mirrors():
    import json
    bp = bundled_presentations()['9_42']
    def J(w, m, route, n, pres=None):
        if route == 'plat2b':
            L = m; wr = mj.plat_writhe_general(w, pres['bottom'], pres['top'], L); pres = dict(pres, writhe=wr)
            lo, hi = mj.le_window_q(*mj.le_window_a(w, L, route, n, wr, pres['bottom'], pres['top']))
        else:
            wr = mj.closure_writhe(w, route); lo, hi = mj.le_window_q(*mj.first_window_a(w, m, route, n, wr))
        return mj.coloured_jones_mod(w, m, n, route, mj.PRIMES, lo, hi, pres=pres)[0]
    cases = [('8_5, 3-strand engine', [-1, 2, 2, 2, -1, 2, 2, 2], 3, 'markov', None, 5),
             ('4_1, 4-plat', mj.plat_word(mj.cont_frac_odd(*mj.BRIDGE['4_1'])), 4, 'plat', None, 5),
             ('9_42, 6-plat', bp[0], 6, 'plat2b', {'bottom': bp[1], 'top': bp[2]}, 4),
             ('3_1, 2 strands', [1, 1, 1], 2, 'markov', None, 5),
             ('6_1, 4 strands', [1, 1, 2, -1, -3, 2, -3], 4, 'markov', None, 5),
             ('8_1, 5 strands', [1, 1, 2, -1, 2, 3, -2, -4, 3, -4], 5, 'markov', None, 3)]
    for name, w, m, route, pres, Nmax in cases:
        neg = [-l for l in w]
        ok = all(J(neg, m, route, N - 1, pres) == mirror_q(J(w, m, route, N - 1, pres)) for N in range(1, Nmax + 1))
        check('mirror: %s, negated word gives P(1/q), N <= %d' % (name, Nmax), ok)


def test_aj_filter():
    sys.path.insert(0, os.path.join(ROOT, 'aj'))
    import qholo
    ok = True
    for (strands, route) in ((3, 'markov'), (2, 'markov'), (4, 'markov'), (5, 'markov'), (4, 'plat'), (6, 'plat2b'), (8, 'plat2b')):
        b = mj.closure_bridges(route, strands)
        for nmax in range(1, 60):
            ok &= qholo.point_order('any', nmax, ([1], strands, route)) == max(3 * nmax + 4, mj.generic_K(nmax, b))
    check('aj/qholo.point_order = max(3 nmax + 4, generic_K(nmax, b)), b from the route', ok)
    check('point_order covers (b+1)n+2 for b = 4, 5 (8_1 as a 5-braid at 5 colours: 26 > 19)',
          qholo.point_order('any', 5, ([1], 5, 'markov')) == 26 and qholo.point_order('any', 5, ([1], 8, 'plat2b')) == 22)


# the words of lean/JonesRec/Recon/CheckMStrand.lean: label -> (strands, word); KnotInfo's braid words for 6_1, 8_1, 10_1
CHECK_M = {'3_1': (2, [1, 1, 1]), '4_1': (3, [1, -2, 1, -2]), '8_5': (3, [-1, 2, 2, 2, -1, 2, 2, 2]),
           '6_1': (4, [1, 1, 2, -1, -3, 2, -3]), '8_1': (5, [1, 1, 2, -1, 2, 3, -2, -4, 3, -4]),
           '10_1': (6, [1, 1, 2, -1, 2, 3, -2, 3, 4, -3, -5, 4, -5]), 'unknot1': (1, []), 'link': (4, [1, 1, 2, -3]),
           'cancel': (4, [1, -1, 1, 2, 3]), 'badletter': (4, [1, 4])}


def test_window_lean():
    """T5: the m-strand mirrors against the Lean definitions on the fixed words and colours of Recon/CheckMStrand.lean."""
    import json
    from test_sharp import lean_records
    r, L = lean_records('JonesRec/Recon/CheckMStrand.lean')
    if r.returncode != 0 or '8_5' not in L:
        check('m-strand mirrors vs Lean (CheckMStrand.lean)', False, 'the Lean file did not run: %s' % (r.stdout[-300:] + r.stderr[-300:]))
        return
    check('CheckMStrand.lean printed every record', all(k in L for k in CHECK_M), '%d records' % len(L))
    stored85 = json.load(open(os.path.join(ROOT, 'out', '8_5_cjones.json')))['word']
    braids = {knot: (m, w) for knot, w, m, f, Nmax, chir in BRAIDS_M}
    check('CheckMStrand words: the stored 8_5, the braids of test_stored, k = m - 1',
          all(k in L for k in CHECK_M) and L['8_5'][1] == stored85
          and all(L[k][1] == braids[k][1] and CHECK_M[k] == braids[k] for k in ('3_1', '6_1', '8_1'))
          and all(L[k][0] == m - 1 and L[k][1] == w for k, (m, w) in CHECK_M.items()))
    mism = {k: [] for k in ('Valid', 'knot', 'sAM', 'sBM', 'writhe', 'leLoM', 'leHiM', 'qLoM', 'qHiM', 'jonesRadiusM',
                            'platGenOrder', 'generic_K', 'log2 crude', 'log2 lin')}
    cases = words = 0
    for name, (m, w0) in CHECK_M.items():
        if name not in L: continue
        k, w, valid, knot, sA, sB, wr, rows = L[name]
        pvalid = all(1 <= abs(l) <= m - 1 for l in w)
        for key, lv, pv in (('Valid', valid, pvalid), ('knot', valid and knot, mj.is_knot_word_m(w, m))):
            if lv != pv: mism[key].append((name, lv, pv))
        if not pvalid: continue                  # out of range: only the two scope flags mean anything
        words += 1
        bot = top = mj.nested_pairing(m); py_wr = mj.closure_writhe(w, 'markov')
        for key, lv, pv in (('knot', knot, mj.is_knot_word_m(w, m)), ('knot', knot, mj.is_plat_knot(w, bot, top, 2 * m)),
                            ('sAM', sA, mj.sAM(w, m)), ('sAM', sA, mj.sAM_plat(w, m, True)),
                            ('sBM', sB, mj.sBM(w, m)), ('sBM', sB, mj.sAM_plat(w, m, False)),
                            ('writhe', wr, py_wr), ('writhe', wr, mj.plat_writhe_general(w, bot, top, 2 * m))):
            if lv != pv: mism[key].append((name, lv, pv))
        for n, loA, hiA, qLo, qHi, R, go, lg, lgl in rows:
            cases += 1
            ploA, phiA = mj.le_window_m(w, m, n, py_wr)
            pq = mj.le_window_q(ploA, phiA)
            for key, lv, pv in (('leLoM', loA, ploA), ('leHiM', hiA, phiA), ('qLoM', qLo, pq[0]), ('qHiM', qHi, pq[1]),
                                ('jonesRadiusM', (-(R // 4), R // 4), mj.crude_window_q(w, n, m)),
                                ('platGenOrder', go, mj.lean_generic_K(n, m)),
                                ('log2 crude', lg, (2 * mj.lean_coeff_bound(w, n, 'crude', m)).bit_length() - 1),
                                ('log2 lin', lgl, (2 * mj.lean_coeff_bound(w, n, 'lin', m)).bit_length() - 1)):
                if lv != pv: mism[key].append((name, n, lv, pv))
            if mj.generic_K(n + 1, mj.closure_bridges('markov', m)) < go: mism['generic_K'].append((name, n, go))
    for key, bad in mism.items():
        unit = '%d words' % len(CHECK_M) if key in ('Valid', 'knot') else \
               '%d words' % words if key in ('sAM', 'sBM', 'writhe') else '%d (word, n) cases' % cases
        check('Lean platGenOrder (k+1) n <= generic_K(n+1, m)' if key == 'generic_K' else 'Lean vs Python: %s' % key,
              not bad, unit if not bad else str(bad[:3]))
    rows = [(name, q) for name in CHECK_M if name in L and L[name][2] for q in L[name][7]]
    check('the fixed cases: m = 1..6, a link, qLoM < 0, qLoM > 0, ends off multiples of 4',
          {CHECK_M[x][0] for x in CHECK_M} == set(range(1, 7)) and any(L[x][2] and not L[x][3] for x in L)
          and any(q[3] < 0 for _, q in rows) and any(q[3] > 0 for _, q in rows) and any(q[1] % 4 or q[2] % 4 for _, q in rows))


# --certify on m strands: (knot, word, strands, extra flags, colours, stored file, chirality of the stored run)
CERTIFY_M = [('3_1', [1, 1, 1], 2, [], 6, 'skein/fixtures/3_1_cjones.json', 'same'),
             ('6_1', [1, 1, 2, -1, -3, 2, -3], 4, [], 4, 'skein/fixtures/6_1_cjones.json', 'mirror'),
             ('4_1', [1, -2, 1, -2], 3, ['--nested'], 5, 'skein/fixtures/4_1_cjones.json', 'same')]


def test_certify_m():
    """--certify for braids on m != 3 strands (and m = 3 with --nested): pipeline_sound_sharpM on the nested plat."""
    import json, tempfile, shutil, subprocess
    from functools import reduce
    from test_sharp import run_main
    prod = lambda l: reduce(lambda x, y: x * y, l, 1)
    W61 = [1, 1, 2, -1, -3, 2, -3]
    # the tables, the certificate and the pinned engine, in process
    check('CERT_THEOREMS_M: pipeline_sound_sharpM (le, lin); the 3-strand table unchanged',
          mj.CERT_THEOREMS_M == {('le', 'lin'): 'pipeline_sound_sharpM', ('le', 'crude'): 'pipeline_sound_q_leM',
                                 ('crude', 'crude'): 'pipeline_sound_q_crudeM'}
          and mj.cert_theorem('le', nested=True) == 'pipeline_sound_sharpM' and mj.cert_theorem('le') == 'pipeline_sound_sharp'
          and mj.cert_level('le', True) == 'lin' and mj.cert_level('crude', True) == 'crude')
    check('certify_window with m: [qLoM, qHiM] = le_window_q(le_window_m); = the 3-strand window at m = 3',
          all(mj.certify_window(w, n, m=m) == mj.le_window_q(*mj.le_window_m(w, m, n))
              and mj.certify_window(w, n, 'crude', m) == mj.crude_window_q(w, n, m)
              for _, w, m, _, _, _, _ in CERTIFY_M for n in range(8))
          and all(mj.certify_window([1, -2, 1, -2], n, m=3) == mj.certify_window([1, -2, 1, -2], n) for n in range(8)))
    n = 3; K = mj.generic_K(n + 1, 4); B = mj.lean_coeff_bound(W61, n, 'lin', 4); ps = mj.cert_primes_for(B)
    cert = lambda **kw: mj.certificate(**dict(dict(word=W61, m=4, route='markov', n=n, window_kind='le', generic_K=K,
                                                   primes_used=ps, hval=True, engine_ok=True, nested=True), **kw))[0]
    check('certificate(nested): 6_1 on 4 strands certified; each condition can fail',
          cert() and not cert(word=[1, 1, 2, -3]) and not cert(route='plat') and not cert(m=1, word=[])
          and not cert(generic_K=4 * n) and cert(generic_K=4 * n + 1) and not cert(primes_used=ps[:-1])
          and not cert(primes_used=ps + ps[:1]) and not cert(hval=False) and not cert(engine_ok=False)
          and not cert(window_kind='sym') and not cert(window_kind='crude') and not cert(nested=False),
          '%d primes, generic_K %d >= platGenOrder %d' % (len(ps), K, 4 * n + 1))
    saved = mj.PLAT_SIXJ
    try:
        mj.PLAT_SIXJ = 'fast'; pin_fast = mj.engine_pinned(nested=True)
        mj.PLAT_SIXJ = 'direct'; pin_direct = mj.engine_pinned(nested=True); pin_slow = mj.engine_pinned(True, nested=True)
    finally:
        mj.PLAT_SIXJ = saved
    check('engine_pinned(nested): the direct 6j families only (not the recurrence, not --slow)',
          pin_direct and not pin_fast and not pin_slow)
    check('generic_K(N, m) >= platGenOrder m n = m n + 1, m = 2..8, N <= 40',
          all(mj.generic_K(N, m) >= mj.lean_generic_K(N - 1, m) == m * (N - 1) + 1 for m in range(2, 9) for N in range(1, 41)))
    # the per-run Lean check with m
    if mj.lean_toolchain() is None:
        check('per-run Lean check: toolchain and built library present', False, 'lean_toolchain() is None'); return
    pm = lambda w, m, n: mj.cert_primes_for(mj.lean_coeff_bound(w, n, 'lin', m))
    good = {n: ('le',) + mj.certify_window(W61, n, m=4) + (pm(W61, 4, n),) for n in (1, 3, 6)}
    src = mj.lean_check_source(W61, good, m=4)[0]
    check('lean_check_source(m): SharpSoundM, Valid, IsKnotWordM, qLoM, jonesCoeffBoundLinM, pipeline_sound_sharpM',
          'import JonesRec.Recon.SharpSoundM' in src and 'Valid 3 ([1, 1, 2, -1, -3, 2, -3] : List ℤ)' in src
          and 'IsKnotWordM 3 (' in src and 'qLoM 3 (' in src and 'qHiM 3 (' in src and '2 * jonesCoeffBoundLinM 3 (' in src
          and '@pipeline_sound_sharpM;' in src and 'jonesCoeffBoundLin (' not in src)
    check('lean_check_run(m): the genuine cases prove', mj.lean_check_run(W61, good, m=4) == {1: True, 3: True, 6: True})
    lo, hi = good[3][1:3]
    bad = {1: good[1], 3: ('le', lo, hi + 1, good[3][3]), 6: good[6][:3] + (good[6][3][:-1],)}
    check('lean_check_run(m): a wrong window, too few primes fail only their colour',
          mj.lean_check_run(W61, bad, m=4) == {1: True, 3: False, 6: False})
    link = [1, 1, 2, -3]
    check('lean_check_run(m): a link word and a letter out of range fail',
          mj.lean_check_run(link, {1: ('le',) + mj.certify_window(link, 1, m=4) + (pm(link, 4, 1),)}, m=4) == {1: False}
          and mj.lean_check_run([1, 4], {1: ('le', 0, 0, pm([1, 4], 4, 1))}, m=4) == {1: False})
    # end to end
    tmp = tempfile.mkdtemp(prefix='test_mstrand_')
    try:
        for knot, w, m, flags, Nmax, f, chir in CERTIFY_M:
            out = os.path.join(tmp, '%s.json' % knot)
            r = run_main(['--braid', ' '.join(map(str, w)), '--strands', str(m), '--nmax', str(Nmax), '--certify', '--out', out] + flags)
            d = json.load(open(out)) if r.returncode == 0 and os.path.exists(out) else {}
            V = d.get('values', {}); S = json.load(open(os.path.join(ROOT, f)))['values']; ok = len(V) == Nmax; bad = []
            for N in range(1, Nmax + 1):
                e = V.get(str(N), {}); n = N - 1
                if not e: ok = False; continue
                P = parse_q(e['J_normalised_q']); St = parse_q(S[str(N)]['J_normalised_q'])
                B = mj.lean_coeff_bound(w, n, 'lin', m); used = e['primes_used']
                this = (e.get('certified') is True and e.get('lean_checked') is True
                        and e.get('cert_theorem') == 'pipeline_sound_sharpM'
                        and e['window'] == list(mj.certify_window(w, n, m=m)) and e['window_kind'] == 'le'
                        and e['generic_K'] >= mj.lean_generic_K(n, m) and prod(used) > 2 * B and prod(used[:-1]) <= 2 * B
                        and e['bound_bits'] == (2 * B).bit_length() and all(e['cert_conditions'].values())
                        and e['engine']['closure'] == 'nested plat, plat_closure_sparse (direct 6j)'
                        and e['engine'].get('plat_sixj') == 'direct' and e['backend'] == 'numpy'
                        and St == (P if chir == 'same' else mirror_q(P)))
                if not this: bad.append(N)
                ok &= this
            pres = d.get('presentation', {})
            ok &= pres.get('L') == 2 * m and pres.get('bottom') == nested(m) and pres.get('knot') is True
            check('--certify %s as a braid on %d strands%s, N <= %d: pipeline_sound_sharpM, Lean-checked, = stored%s'
                  % (knot, m, ' ' + ' '.join(flags) if flags else '', Nmax, '' if chir == 'same' else ' mirrored'), ok,
                  '' if ok else 'colours %s; %s' % (bad, r.stdout[-300:] + r.stderr[-300:]))
            if knot == '4_1':   # the same word on the 3-strand engine: pipeline_sound_sharp, the same polynomials and windows
                out3 = os.path.join(tmp, '4_1_three.json')
                r3 = run_main(['--braid', '1 -2 1 -2', '--strands', '3', '--nmax', str(Nmax), '--certify', '--out', out3])
                V3 = json.load(open(out3))['values'] if r3.returncode == 0 and os.path.exists(out3) else {}
                ok3 = len(V3) == Nmax and all(V3[s]['cert_theorem'] == 'pipeline_sound_sharp' and V3[s]['certified']
                                               and V3[s]['J_normalised_q'] == V[s]['J_normalised_q']
                                               and V3[s]['window'] == V[s]['window'] for s in V3)
                check('4_1 --nested = the 3-strand certified run (polynomials, windows)', ok3 and d.get('plat') == {'nested': True})
        # the engine that runs is the sparse plat engine with direct families, at every call
        out = os.path.join(tmp, 'spy.json')
        r = run_main(['--braid', ' '.join(map(str, W61)), '--strands', '4', '--nmin', '3', '--nmax', '3', '--certify', '--out', out],
                     patch='_pcs = plat_closure_sparse\n'
                           'def plat_closure_sparse(mp, word, b, n, bottom=None, top=None, direct=None):\n'
                           '    assert direct is True, "not the direct families"\n'
                           '    return _pcs(mp, word, b, n, bottom, top, direct)\n'
                           'def plat_closure_general(*a, **k): raise AssertionError("the dense engine ran")\n'
                           'def markov_closure_fast(*a, **k): raise AssertionError("the 3-strand engine ran")')
        e = json.load(open(out))['values']['3'] if r.returncode == 0 and os.path.exists(out) else {}
        check('the engine that runs: sparse plat engine, direct 6j families', e.get('certified') is True,
              '' if e else r.stderr[-300:])
        # refusals
        cmd = lambda w, m, *extra: ['--braid', w, '--strands', str(m), '--nmax', '2', '--certify'] + list(extra)
        env_run = lambda env, argv: subprocess.run([sys.executable, os.path.join(ROOT, 'skein', 'modjones.py')] + argv,
                                                   capture_output=True, text=True, cwd=ROOT, env=dict(os.environ, **env))
        refusals = [('a link word on 4 strands', run_main(cmd('1 1 2 -3', 4)), 'IsKnotWordM'),
                    ('the recurrence 6j families (MJ_PLAT_SIXJ=fast)', env_run({'MJ_PLAT_SIXJ': 'fast'}, cmd('1 1 1', 2)), 'recurrence'),
                    ('a non-numpy backend (MJ_BACKEND=cupy_sim)', env_run({'MJ_BACKEND': 'cupy_sim'}, cmd('1 1 1', 2)), 'MJ_BACKEND=cupy_sim'),
                    ('one strand', run_main(cmd('', 1)), '1 strand'),
                    ('--nested with --bridge', run_main(['--bridge', '4_1', '--nested', '--nmax', '2', '--certify']), '--nested')]
        for name, r, why in refusals:
            okr = r.returncode == 2 and why in r.stderr and 'N=' not in r.stdout
            check('--certify refused: %s' % name, okr, '' if okr else r.stderr[-200:])
        # a failing Lean check leaves the colour uncertified
        out2 = os.path.join(tmp, 'bad.json')
        r = run_main(['--braid', '1 1 1', '--strands', '2', '--nmin', '3', '--nmax', '3', '--certify', '--out', out2],
                     patch='_lcs = lean_check_source\n'
                           'lean_check_source = lambda w, c, level=None, m=None: _lcs(w, {n: (k, lo, hi + 1, p) for n, (k, lo, hi, p) in c.items()}, level, m)')
        e = json.load(open(out2))['values']['3'] if os.path.exists(out2) else {}
        ok = (r.returncode == 0 and e.get('lean_checked') is False and e.get('certified') is False and e.get('cert_theorem') is None
              and 'FAILED at N = [3]' in r.stdout)
        check('a failing Lean check makes the colour uncertified', ok, '' if ok else r.stdout[-300:])
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == '__main__':
    print('filter:'); test_filter()
    print('genericity:'); test_genericity()
    print('one-bridge:'); test_one_bridge()
    print('converter:'); test_converter()
    print('engines:'); test_engines()
    print('sparse-gen:'); test_sparse_genericity()
    print('stored:'); test_stored()
    print('mirrors:'); test_mirrors()
    print('aj filter:'); test_aj_filter()
    if '--skip-lean' not in sys.argv:
        print('window-lean:'); test_window_lean()
        print('certify-m:'); test_certify_m()
    print('\n%s' % ('all m-strand checks pass' if not fails else 'FAILED: ' + ', '.join(fails)))
    sys.exit(1 if fails else 0)
