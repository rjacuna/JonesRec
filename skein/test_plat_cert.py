"""The plat routes of skein/modjones.py and their certification: the plat data, the engine mirror, the plat window and
bound mirrors, and --certify on plats (plats on 2b strands with any non-crossing cups and caps; route 'plat' = the
two-bridge 4-plat of --bridge, route 'plat2b' = a spherogram 2b-plat of --plat2b or explicit pairings of --plat).  A
plat knot certifies at stage C2 on pipeline_sound_sharpP (lean/JonesRec/Recon/SharpSoundP.lean): Le's plat window
[qLoP, qHiP], the sharp bound jonesCoeffBoundLinP = (n+1)^(b-1) 3^(n|w|), the plat parity PlatParity decided in Lean
per run; stage C1 (pipeline_sound_q_leP, the crude bound jonesCoeffBoundCrudeP) is the fallback when
Recon/SharpSoundP.lean is missing.

  data        plat_writhe_general (the orientation walk, Lean's platWrithe) = plat_writhe on every stored 4-plat and
              every BRIDGE entry, = the recorded (spherogram) writhe on the stored 6-plat and on every entry of
              the bundled bridge database; all of them are plat knots (is_plat_knot); plat_anti and loops_bt
              (Lean's platAnti, loopsBT): the writhe differs from the exponent sum by twice the signed antiparallel
              letters, a nested plat has no antiparallel letter and m circles, the standard pairings b; the plat
              parity (wr + anti + c0 + 1 even: the q-variable phase is 1) on every stored and cached knot and on
              random plat knots, and it fails for some two-component plats (so it says something)
  eword       plat_eword: [1, 3] for the 4-plat, [1, 3, 5, 2] for 9_42's 6-plat, m^2 letters for the nested
              plat on 2m strands; the Kauffman bracket (an exact state sum over Z[A, 1/A]) of each plat equals that
              of the trace closure of word ++ Eword on the same strands, for the 26 cached plats with b <= 3 and 100
              random plats with b = 1..4 and random pairings
  windows     le_window_p (leLoP, leHiP from platSA / platSB) is le_window_a on the plat routes; every stored plat
              colour (the 4-plats and 9_42) lies in [qLoP, qHiP], which lies in the crude window crude_window_p
              (jonesRadiusP with the cup-cap letters' cost 2n|Eword|); its coefficients are at most the sharp plat
              bound (n+1)^(b-1) 3^(n|w|) (jonesCoeffBoundLinP, proved), which is at most the crude one
              3^(|w| n^2) 4^((L-1) n) 2^(n |Eword|); the crude radius and bound by their formulas on 9_42
  mirror      the engine mirror: the sparse plat engine with the direct 6j families (Lean's EngineP) equals
              plat_closure_fast bit for bit on every stored 4-plat word at N = 1..8 (64 points each); residue_values
              with ENGINE_MIRROR gives the same values; with ENGINE_MIRROR every plat closure (route 'plat', 'plat2b'
              and a nested Markov closure) is plat_closure_sparse with direct=True and plat_closure_fast never runs,
              closure_engine names it, engine_pinned(plat=True) needs it; closure_record records the 6j families that
              actually run (plat_sixj: none for plat_closure_fast, 'fast' for the recurrence engines, 'direct' for the
              mirror), whatever MJ_PLAT_SIXJ says
  cli         --engine-mirror: --bridge 4_1 (N <= 6) and --plat2b 9_42 (N <= 4) equal the stored runs and record the
              sparse direct engine; the 3-strand engine is kept for a 3-braid; --plat W --bottom --top (explicit
              pairings) = --plat2b 9_42; refused: --engine-mirror with MJ_PLAT_SIXJ=fast or --slow, a --plat2b
              presentation whose recorded writhe is not the walk's, --plat with a crossing pairing; the --out file
              records the plat data (writhe_walk, anti, loops_bt, sA, sB, eword); a plain plat run interpolates first on
              [qLoP, qHiP], raises when a plat knot fails there, and falls back to the widened windows out of scope
  lean        (skipped with --skip-lean, or without the built library) Lean's platComponents, platWrithe, platAnti,
              loopsBT, letterSum and IsPlatKnot (Engine/Plat/Data.lean) against the Python on every stored and cached
              plat, the BRIDGE 4-plats and random plats; Lean's platSA / platSB (Recon/Le/StatesP.lean) against
              plat_sA / plat_sB when that module is built
  checkplat   (skipped with --skip-lean) the records of lean/JonesRec/Recon/CheckPlat.lean (fixed plats: the stored
              4-plats of 4_1, 5_2, 6_1, 7_7, 8_9, the stored 6-plat of 9_42, 8_5 as a nested 6-plat, a two-component
              plat, a plat with a crossing pairing; n in {0, 1, 2, 5, 9}) against the mirrors: IsPlat, IsPlatKnot,
              PlatParity, platWrithe, platAnti, loopsBT, |Eword|, platSA, platSB, leLoP, leHiP, qLoP, qHiP,
              jonesRadiusP, platGenOrder, Nat.log2 (2 jonesCoeffBoundCrudeP), Nat.log2 (2 jonesCoeffBoundLinP); the
              nested plat's window is the Markov one (le_window_m)
  certify-p   (skipped with --skip-lean) --certify on plats: CERT_THEOREMS_P (stage C2 pipeline_sound_sharpP, C1, C0),
              certificate() on the plat routes (each condition can fail), is_plat / plat_parity_lean / plat_scope,
              generic_K(N, b) >= platGenOrder b n; the per-run Lean check (lean_check_source / lean_check_run with
              plat: IsPlatKnot, PlatParity, platWrithe, qLoP / qHiP, primes, distinctness, 2 jonesCoeffBoundLinP <
              prod p naming pipeline_sound_sharpP, importing Recon/SharpSoundP): the genuine cases prove, a wrong
              window / too few primes / a wrong writhe fail, a link fails IsPlatKnot and PlatParity, the crude level
              (C1) still proves; end to end: --certify --bridge 4_1 (N <= 12), --certify --plat2b 9_42 and the same
              6-plat by --plat with explicit pairings (N <= 6) certify on pipeline_sound_sharpP with lean_checked true,
              cert_bound_level 'lin' and the stored polynomials, on plat_closure_sparse(direct=True) only; the
              stage-C1 fallback (plat_sharp_available false: the sharp module missing) certifies on
              pipeline_sound_q_leP importing Recon/Plat/QSound and records cert_fallback; refused: a link, a crossing
              pairing, a 2-plat, a failing parity, MJ_BACKEND != numpy, MJ_PLAT_SIXJ=fast; a failing Lean check leaves
              the colour uncertified; the certified prime counts of 4_1, 7_7, 8_9 and 9_42 at N = 10, 20, 30 (sharp,
              and crude for comparison)

    sage -python skein/test_plat_cert.py [--skip-lean]
"""
import sys, os, json, glob, random, itertools, subprocess, tempfile, shutil, ast
from collections import Counter
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'skein'))
import numpy as np
import modjones as mj

fails = []
from bridgepres import bundled_presentations

def check(name, ok, detail=''):
    print('  %-66s %s%s' % (name, 'ok' if ok else 'FAILED', (' ' + detail) if detail else ''), flush=True)
    if not ok: fails.append(name)


def parse_q(s):
    P = {}
    for t in s.replace(' ', '').split('+'):
        if not t: continue
        if '*q^' in t: c, e = t.split('*q^'); P[int(e)] = int(c)
        else: P[0] = int(t)
    return P


def stored_plats():
    """[(file, route, word, bottom, top, L, recorded writhe or None, values)] of every stored plat run."""
    out = []
    for f in sorted(glob.glob(os.path.join(ROOT, 'skein', 'fixtures', '*_cjones.json'), recursive=True)):
        d = json.load(open(f)); r = d.get('route')
        if r not in ('plat', 'plat2b') or not d.get('word'): continue
        bo, to, L = mj.plat_pairings(d['word'], d['strands'], r, d.get('plat'))
        out.append((os.path.relpath(f, ROOT), r, d['word'], bo, to, L, (d.get('plat') or {}).get('writhe'), d['values']))
    return out


def cached_plats():
    """{knot: (word, bottom, top, L, spherogram writhe)} of the bundled bridge database."""
    bp = bundled_presentations()
    return {k: (w, bo, to, 2 * b, wr) for k, (w, bo, to, b, wr) in bp.items()}


def bridge_plats():
    return {k: mj.plat_word(mj.cont_frac_odd(*pq)) for k, pq in mj.BRIDGE.items()}


def random_pairing(rng, L):
    """A random non-crossing perfect pairing of 1..L (a random state of ncp_path's search)."""
    mj.ncp_path([[2 * i + 1, 2 * i + 2] for i in range(L // 2)], L)
    c = rng.choice(sorted(mj._EWORD_PATHS[L]))
    return [[i, c[i]] for i in range(1, L + 1) if i < c[i]]


def random_plats(seed, count, bmax=4, wmax=7):
    rng = random.Random(seed); out = []
    for t in range(count):
        b = rng.randint(1, bmax); L = 2 * b
        w = [rng.choice((1, -1)) * rng.randint(1, L - 1) for _ in range(rng.randint(0, wmax))] if L > 2 else \
            [rng.choice((1, -1)) for _ in range(rng.randint(0, wmax))]
        out.append((w, random_pairing(rng, L), random_pairing(rng, L), L))
    return out


def exponent_sum(w): return sum(1 if l > 0 else -1 for l in w)


def test_data():
    S = mj.STD4; bad = []
    for f, r, w, bo, to, L, wr, _ in stored_plats():
        walk = mj.plat_writhe_general(w, bo, to, L)
        if not mj.is_plat_knot(w, bo, to, L) or walk != (mj.plat_writhe(w) if r == 'plat' else wr): bad.append(f)
    nst = len(stored_plats())
    check('stored plats: knots, walk writhe = plat_writhe / the recorded writhe', not bad, '%d runs%s' % (nst, '' if not bad else ' ' + str(bad)))
    bad = [k for k, w in bridge_plats().items() if not mj.is_plat_knot(w, S, S, 4) or mj.plat_writhe_general(w, S, S, 4) != mj.plat_writhe(w)]
    check('BRIDGE 4-plats: knots, walk writhe = plat_writhe', not bad, '%d entries%s' % (len(mj.BRIDGE), '' if not bad else ' ' + str(bad)))
    C = cached_plats()
    bad = [k for k, (w, bo, to, L, wr) in C.items() if not mj.is_plat_knot(w, bo, to, L) or mj.plat_writhe_general(w, bo, to, L) != wr]
    check('Bridge catalog: knots, walk writhe = spherogram writhe', not bad, '%d entries%s' % (len(C), '' if not bad else ' ' + str(bad)))
    # anti and loops: wr = eps - 2 * (signed antiparallel letters)
    def signed_anti(w, bo, to, L):
        _, o = mj.plat_traverse(w, bo, to, L)
        return sum((1 if l > 0 else -1) for i, l in enumerate(w) if o[(i, abs(l))] != o[(i, abs(l) + 1)])
    allp = [(w, bo, to, L) for _, _, w, bo, to, L, _, _ in stored_plats()] + [(w, bo, to, L) for w, bo, to, L, _ in C.values()] \
        + random_plats(11, 200)
    ok = all(mj.plat_writhe_general(w, bo, to, L) == exponent_sum(w) - 2 * signed_anti(w, bo, to, L)
             and mj.plat_anti(w, bo, to, L) == sum(1 for i, l in enumerate(w)
                                                   if mj.plat_traverse(w, bo, to, L)[1][(i, abs(l))] != mj.plat_traverse(w, bo, to, L)[1][(i, abs(l) + 1)])
             and abs(signed_anti(w, bo, to, L)) <= mj.plat_anti(w, bo, to, L) for w, bo, to, L in allp)
    rng = random.Random(3)
    nest = all(mj.plat_anti(w, mj.nested_pairing(m), mj.nested_pairing(m), 2 * m) == 0
               and mj.loops_bt(mj.nested_pairing(m), mj.nested_pairing(m), 2 * m) == m
               for m in range(1, 7) for w in [[rng.choice((1, -1)) * rng.randint(1, max(m - 1, 1)) for _ in range(8)] if m > 1 else []])
    std = all(mj.loops_bt([[2 * i + 1, 2 * i + 2] for i in range(b)], [[2 * i + 1, 2 * i + 2] for i in range(b)], 2 * b) == b for b in range(1, 7))
    check('plat_anti, loops_bt: wr = eps - 2 signed anti; nested: anti 0, m circles', ok and nest and std, '%d plats' % len(allp))
    knots = [p for p in allp if mj.is_plat_knot(*p)]
    links = [p for p in random_plats(12, 300) if not mj.is_plat_knot(*p) and mj.plat_traverse(p[0], p[1], p[2], p[3])[0] == 2]
    par_k = all(mj.plat_parity(*p) for p in knots); par_l = sum(not mj.plat_parity(*p) for p in links)
    check('plat parity wr + anti + c0 + 1 even on knots; odd on some 2-component plats', par_k and par_l > 0,
          '%d knots, %d of %d links odd' % (len(knots), par_l, len(links)))


def bracket(word, L, bottom, top):
    """The Kauffman bracket of a plat of `word` (letters +-k crossings, ('e', k) a cup-cap e_k) on L strands with cups
    `bottom` and caps `top`: an exact state sum, {A-exponent: coefficient}, delta = -A^2 - A^-2 per circle."""
    W = len(word); cr = [t for t, l in enumerate(word) if not isinstance(l, tuple)]
    tot = Counter()
    for st in itertools.product((0, 1), repeat=len(cr)):
        s = dict(zip(cr, st)); parent = {}
        def f(x):
            while parent.setdefault(x, x) != x: parent[x] = parent[parent[x]]; x = parent[x]
            return x
        def u(x, y): parent[f(x)] = f(y)
        for a, b in bottom: u((0, a), (0, b))
        for a, b in top: u((W, a), (W, b))
        e = 0
        for t, l in enumerate(word):
            if isinstance(l, tuple): k = l[1]; sm = 1
            else:
                k = abs(l); sm = s[t]; e += (1 if l > 0 else -1) * (1 if sm == 0 else -1)
            for i in range(1, L + 1):
                if sm == 0 or i not in (k, k + 1): u((t, i), (t + 1, i))
            if sm == 1: u((t, k), (t, k + 1)); u((t + 1, k), (t + 1, k + 1))
        for t in range(W + 1):
            for i in range(1, L + 1): f((t, i))
        poly = Counter({e: 1})
        for _ in range(len({f(x) for x in parent})):
            new = Counter()
            for ex, co in poly.items(): new[ex + 2] -= co; new[ex - 2] -= co
            poly = new
        tot.update(poly)
    return {k: v for k, v in tot.items() if v}


def test_eword():
    C = cached_plats()
    check('plat_eword: [1, 3] (4-plat), [1, 3, 5, 2] (9_42), nested 2m-plat m^2 letters',
          mj.plat_eword(mj.STD4, mj.STD4, 4) == [1, 3] and mj.plat_eword(C['9_42'][1], C['9_42'][2], 6) == [1, 3, 5, 2]
          and mj.ncp_path(mj.nested_pairing(3), 6) == [2, 4, 3]
          and all(len(mj.plat_eword(mj.nested_pairing(m), mj.nested_pairing(m), 2 * m)) == m * (m - 1) + m for m in range(1, 7)))
    def same(w, bo, to, L):
        nest = mj.nested_pairing(L)
        return bracket(w, L, bo, to) == bracket(list(w) + [('e', j) for j in mj.plat_eword(bo, to, L)], 2 * L, nest, nest)
    cached = [k for k, (w, bo, to, L, _) in C.items() if L <= 6]
    bad = [k for k in cached if not same(*C[k][:4])]
    rnd = random_plats(5, 100, 4, 6)
    bad += [str(p) for p in rnd if not same(*p)]
    check('bracket(plat) = bracket(trace closure of word ++ Eword), exact', not bad,
          '%d cached, %d random plats%s' % (len(cached), len(rnd), '' if not bad else ' ' + str(bad[:3])))
    try: mj.ncp_path([[1, 3], [2, 4]], 4); refused = False
    except ValueError: refused = True
    check('ncp_path refuses a crossing pairing', refused)
    try: mj.plat_eword([[1, 3], [2, 4]], mj.STD4, 4); refused = False
    except ValueError: refused = True
    check('plat_eword (Lean\'s Eword recursion) refuses a crossing pairing', refused)
    allp = [(w, bo, to, L) for _, _, w, bo, to, L, _, _ in stored_plats()] + [p[:4] for p in cached_plats().values()] \
        + random_plats(13, 300, 5, 6)
    check('|Eword| = loops_bt (mod 2) (numerics: not proved in Lean)',
          all(len(mj.plat_eword(bo, to, L)) % 2 == mj.loops_bt(bo, to, L) % 2 for w, bo, to, L in allp), '%d plats' % len(allp))


def test_windows():
    tot = 0; bad = []; badb = []; ends = 0
    for f, r, w, bo, to, L, wr, vals in stored_plats():
        wr = mj.closure_writhe(w, r, {'writhe': wr} if r == 'plat2b' else None)
        for N, v in vals.items():
            n = int(N) - 1; P = parse_q(v['J_normalised_q']); tot += 1
            lo, hi = mj.certify_window_p(w, bo, to, L, n, 'le'); clo, chi = mj.certify_window_p(w, bo, to, L, n, 'crude')
            ref = mj.le_window_q(*mj.le_window_a(w, L, r, n, wr, bo if r == 'plat2b' else None, to if r == 'plat2b' else None))
            mx = max(abs(c) for c in P.values())
            if not ((lo, hi) == ref and lo <= min(P) and max(P) <= hi and clo <= lo and hi <= chi): bad.append((f, N))
            if not mx <= mj.lean_coeff_bound_p(w, bo, to, L, n, 'lin') <= mj.lean_coeff_bound_p(w, bo, to, L, n, 'crude'):
                badb.append((f, N))
            ends += (min(P), max(P)) == (lo, hi)
    check('stored plat colours in [qLoP, qHiP] (= le_window_a) inside the crude window', not bad,
          '%d colours, both ends attained in %d%s' % (tot, ends, '' if not bad else ' ' + str(bad[:4])))
    check('stored plat coefficients <= (n+1)^(b-1) 3^(n|w|) <= the crude plat bound', not badb,
          '%d colours; jonesCoeffBoundLinP%s' % (tot, '' if not badb else ' ' + str(badb[:4])))
    w, bo, to, L, wr = cached_plats()['9_42']
    ok = all(mj.plat_radius(w, bo, to, L, n) == (n * n + 2 * n) * 1 + 27 * n * n + 20 * n + 8 * n
             and mj.lean_coeff_bound_p(w, bo, to, L, n, 'crude') == 3 ** (9 * n * n) * 4 ** (5 * n) * 2 ** (4 * n)
             and mj.lean_coeff_bound_p(w, bo, to, L, n, 'lin') == (n + 1) ** 2 * 3 ** (9 * n)
             and mj.le_window_p(w, bo, to, L, n) == (-9 * n * n - 2 * n * 4 - (n * n + 2 * n), 9 * n * n + 2 * n * 3 - (n * n + 2 * n))
             for n in range(10))
    check('9_42: jonesRadiusP, the crude and sharp bounds, leLoP / leHiP by formula', ok,
          'sA %d sB %d |Eword| %d' % (mj.plat_sA(w, bo, to, L), mj.plat_sB(w, bo, to, L), len(mj.plat_eword(bo, to, L))))


def test_mirror():
    import time
    words = {}
    for f, r, w, *_ in stored_plats():
        if r == 'plat': words.setdefault(tuple(w), f)
    p = mj.PRIMES[0]; t = time.time(); bad = []; npts = 0
    for w in words:
        for N in range(1, 9):
            n = N - 1; pts = np.array(mj.points_for_prime(p, N, 64, 1, b=2), dtype=np.int64)
            a = mj.plat_closure_fast(mj.ModPoints(p, pts), list(w), n)
            b = mj.plat_closure_sparse(mj.ModPoints(p, pts), list(w), 2, n, mj.STD4, mj.STD4, direct=True)
            npts += len(pts)
            if not np.array_equal(np.asarray(a) % p, np.asarray(b) % p): bad.append((w, N))
    check('sparse direct 6j (EngineP) = plat_closure_fast on stored 4-plats, N <= 8', not bad,
          '%d words, %d values, %.1f s%s' % (len(words), npts, time.time() - t, '' if not bad else ' ' + str(bad[:3])))
    saved = (mj.ENGINE_MIRROR, mj.plat_closure_fast, mj.plat_closure_sparse, mj.plat_closure_general, mj.PLAT_SIXJ)
    calls = []
    try:
        C = cached_plats(); w942, bo, to, L, _ = C['9_42']
        cases = [(list(w), 4, 'plat', None) for w in list(words)[:6]] + [(w942, 6, 'plat2b', {'bottom': bo, 'top': to, 'writhe': 1}),
                                                                        ([1, 1, 2, -1, -3, 2, -3], 4, 'markov', None)]
        same = True
        for w, m, r, pres in cases:
            for N in (1, 3, 5):
                mj.ENGINE_MIRROR = False; r0 = mj.residue_values(w, m, N - 1, r, mj.PRIMES[1], 24, 1, 4096, True, pres)
                mj.ENGINE_MIRROR = True; r1 = mj.residue_values(w, m, N - 1, r, mj.PRIMES[1], 24, 1, 4096, True, pres)
                same &= r0 == r1
        check('residue_values: ENGINE_MIRROR on = off (4-plats, 9_42, 6_1 nested)', same)
        real_sparse = saved[2]
        def spy_sparse(mp, word, b, n, bottom=None, top=None, direct=None):
            calls.append(('sparse', direct)); return real_sparse(mp, word, b, n, bottom, top, direct)
        def no_fast(*a, **k): calls.append(('fast', None)); raise AssertionError('plat_closure_fast ran')
        def no_dense(*a, **k): calls.append(('dense', None)); raise AssertionError('the dense plat engine ran')
        mj.ENGINE_MIRROR = True; mj.PLAT_SIXJ = 'fast'
        mj.plat_closure_fast = no_fast; mj.plat_closure_sparse = spy_sparse; mj.plat_closure_general = no_dense
        for w, m, r, pres in cases:
            mj.residue_values(w, m, 3, r, mj.PRIMES[2], 16, 1, 4096, True, pres)
        check('ENGINE_MIRROR: every plat closure is plat_closure_sparse(direct=True)',
              calls and all(c == ('sparse', True) for c in calls), '%d calls' % len(calls))
        names = {r: mj.closure_engine(r, m, True, 3, pres) for w, m, r, pres in cases}
        pin = mj.engine_pinned(plat=True); mj.ENGINE_MIRROR = False; unpin = mj.engine_pinned(plat=True)
        names_off = mj.closure_engine('plat', 4, True, 3)
        check('closure_engine / engine_pinned(plat) follow the mirror',
              set(names.values()) == {'plat_closure_sparse (direct 6j)', 'nested plat, plat_closure_sparse (direct 6j)'}
              and names_off == 'plat_closure_fast' and pin and not unpin, str(names))
    finally:
        mj.ENGINE_MIRROR, mj.plat_closure_fast, mj.plat_closure_sparse, mj.plat_closure_general, mj.PLAT_SIXJ = saved
    # the recorded 6j families are the ones that run (closure_record), whatever MJ_PLAT_SIXJ says
    saved = (mj.ENGINE_MIRROR, mj.PLAT_SIXJ); rec = {}
    try:
        C = cached_plats(); w942, bo, to, L, _ = C['9_42']; pres = {'bottom': bo, 'top': to, 'writhe': 1}
        for mirror, sixj in ((False, 'fast'), (False, 'direct'), (True, 'direct')):
            mj.ENGINE_MIRROR, mj.PLAT_SIXJ = mirror, sixj
            rec[(mirror, sixj)] = (mj.closure_record('plat', 4, True, 5), mj.closure_record('plat2b', 6, True, 5, pres),
                                   mj.closure_record('markov', 3, True, 5), mj.closure_record('plat', 4, False, 5))
    finally:
        mj.ENGINE_MIRROR, mj.PLAT_SIXJ = saved
    ok = all(r[0] == {'closure': 'plat_closure_fast'} for k, r in rec.items() if not k[0]) \
        and rec[(False, 'fast')][1] == {'closure': 'plat_closure_sparse', 'plat_sixj': 'fast'} \
        and rec[(False, 'direct')][1] == rec[(True, 'direct')][1] == {'closure': 'plat_closure_sparse (direct 6j)', 'plat_sixj': 'direct'} \
        and rec[(True, 'direct')][0] == {'closure': 'plat_closure_sparse (direct 6j)', 'plat_sixj': 'direct'} \
        and all(r[2] == {'closure': 'markov_closure_fast'} and r[3] == {'closure': 'plat_closure_mod'} for r in rec.values())
    check('closure_record: plat_sixj is what the closure runs (none for plat_closure_fast)', ok, '' if ok else str(rec))


def run_main(argv, patch=None, env=None):
    """modjones.py's command line in a subprocess; `patch` is Python inserted just before the command-line block."""
    path = os.path.join(ROOT, 'skein', 'modjones.py')
    e = dict(os.environ, **(env or {}))
    if patch is None:
        return subprocess.run([sys.executable, path] + argv, capture_output=True, text=True, cwd=ROOT, env=e)
    code = ("import sys; sys.argv = %r; src = open(%r).read(); marker = \"if __name__ == '__main__':\"\n"
            "src = src.replace(marker, %r + '\\n' + marker, 1)\n"
            "exec(compile(src, %r, 'exec'), {'__name__': '__main__', '__file__': %r})") % ([path] + argv, path, patch, path, path)
    return subprocess.run([sys.executable, '-c', code], capture_output=True, text=True, cwd=ROOT, env=e)


def test_cli():
    tmp = tempfile.mkdtemp(prefix='test_plat_cert_')
    try:
        def run_and_load(argv, name, stored, **kw):
            out = os.path.join(tmp, name); r = run_main(argv + ['--out', out], **kw)
            d = json.load(open(out)) if r.returncode == 0 and os.path.exists(out) else None
            S = json.load(open(os.path.join(ROOT, stored)))['values']
            same = d is not None and all(v['J_normalised_q'] == S[k]['J_normalised_q'] for k, v in d['values'].items())
            return r, d, same
        r, d, same = run_and_load(['--bridge', '4_1', '--nmax', '6', '--engine-mirror'], 'b41.json', 'skein/fixtures/4_1_cjones.json')
        eng = d and d['values']['6']['engine']
        check('--engine-mirror --bridge 4_1, N <= 6 = the stored run, sparse direct engine',
              same and eng['closure'] == 'plat_closure_sparse (direct 6j)' and eng.get('engine_mirror') is True
              and d['values']['6']['certified'] is False, r.stderr[-300:] if not same else '')
        pr = d and d['presentation']
        check('the --out file records the plat data', pr is not None and pr.get('writhe_walk') == 0 and pr.get('anti') == 3
              and pr.get('loops_bt') == 2 and pr.get('sA') == 3 and pr.get('sB') == 3 and pr.get('eword') == 2, str(pr))
        r, d, same = run_and_load(['--plat2b', '9_42', '--nmax', '4', '--engine-mirror'], 'p942.json', 'skein/fixtures/ladder_9_42_cjones.json')
        check('--engine-mirror --plat2b 9_42, N <= 4 = the stored run, sparse direct engine',
              same and d['values']['4']['engine']['closure'] == 'plat_closure_sparse (direct 6j)', r.stderr[-300:] if not same else '')
        r, d, same = run_and_load(['--bridge', '4_1', '--nmax', '4'], 'b41f.json', 'skein/fixtures/4_1_cjones.json')
        check('without the mirror --bridge still runs plat_closure_fast', same and d['values']['4']['engine']['closure'] == 'plat_closure_fast')
        r = run_main(['--braid', '1 -2 1 -2', '--strands', '3', '--nmax', '2', '--engine-mirror'])
        check('--engine-mirror on a 3-braid keeps the 3-strand engine', r.returncode == 0 and 'markov_closure_fast' in r.stdout,
              r.stderr[-200:])
        fake = ("import types as _t, sys as _s\n_m = _t.ModuleType('bridgepres')\n"
                "_m.bridge_presentation = lambda name: ([1, -4, -3, 5, -3, -4, -4, 3, -2], [[1, 4], [2, 3], [5, 6]], "
                "[[1, 2], [3, 4], [5, 6]], 3, 3)\n_s.modules['bridgepres'] = _m")
        eng4 = d and d['values']['4']['engine']
        check('without the mirror the record has no plat_sixj (plat_closure_fast builds no plat 6j family)',
              eng4 is not None and 'plat_sixj' not in eng4)
        r, d, same = run_and_load(['--plat', '1 -4 -3 5 -3 -4 -4 3 -2', '--bottom', '1 4, 2 3, 5 6', '--top', '[[1,2],[3,4],[5,6]]',
                                   '--nmax', '4'], 'x942.json', 'skein/fixtures/ladder_9_42_cjones.json')
        check('--plat W --bottom --top (explicit pairings) = --plat2b 9_42 = the stored run',
              same and d['plat'] == {'bottom': [[1, 4], [2, 3], [5, 6]], 'top': [[1, 2], [3, 4], [5, 6]], 'writhe': 1}
              and d['route'] == 'plat2b' and d['values']['4']['window'] == list(mj.certify_window_p(*CHECK_P['9_42'], 3))
              and d['values']['4']['window_kind'] == 'le', r.stderr[-300:] if not same else '')
        # the first window of a plain plat run is [qLoP, qHiP]; a plat knot failing there raises (the window is proved),
        # a run out of that scope falls back to the symmetric window
        shrink = '_cwp = certify_window_p\ncertify_window_p = lambda *a, **k: (lambda lh: (lh[0], lh[0]))(_cwp(*a, **k))'
        r = run_main(['--bridge', '4_1', '--nmin', '3', '--nmax', '3'], patch=shrink)
        okr = r.returncode != 0 and 'jonesQP_supportedIn_le' in r.stderr and 'RuntimeError' in r.stderr
        check('a plain plat run that fails on [qLoP, qHiP] raises', okr, '' if okr else r.stderr[-300:])
        r, d, same = run_and_load(['--bridge', '4_1', '--nmin', '3', '--nmax', '3'], 'sym41.json', 'skein/fixtures/4_1_cjones.json',
                                  patch=shrink + '\nplat_scope = lambda *a: False')
        check('out of the plat scope it falls back to the symmetric window', same and d['values']['3']['window_kind'] == 'sym',
              r.stderr[-300:] if not same else '')
        refusals = [('--plat with a crossing pairing', run_main(['--plat', '2', '--bottom', '1 3, 2 4', '--nmax', '2']), "IsPlat"),
                    ('--engine-mirror with MJ_PLAT_SIXJ=fast', run_main(['--bridge', '4_1', '--nmax', '2', '--engine-mirror'],
                                                                        env={'MJ_PLAT_SIXJ': 'fast'}), 'MJ_PLAT_SIXJ=fast'),
                    ('--engine-mirror --slow', run_main(['--bridge', '4_1', '--nmax', '2', '--engine-mirror', '--slow']), '--slow'),
                    ('--plat2b with a recorded writhe not the walk\'s', run_main(['--plat2b', '9_42', '--nmax', '2'], patch=fake),
                     'orientation walk')]
        for name, r, why in refusals:
            ok = r.returncode == 2 and why in r.stderr and 'N=' not in r.stdout
            check('refused: %s' % name, ok, '' if ok else (r.stdout[-200:] + r.stderr[-200:]))
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def lean_values(src):
    """{label: tuple} from the `#eval ("label", ...)` lines a temporary Lean file prints (lean run directly with the
    workspace's LEAN_PATH, as skein/test_lean_engine.py does), or None without the toolchain."""
    tc = mj.lean_toolchain()
    if tc is None: return None
    lean, ldir, lpath = tc
    tmp = tempfile.mkdtemp(prefix='jonesrec_platdata_'); path = os.path.join(tmp, 'PlatData.lean')
    open(path, 'w').write(src)
    try: r = subprocess.run([lean, path], cwd=ldir, capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=lpath))
    finally: shutil.rmtree(tmp, ignore_errors=True)
    out = {}; recs = []
    for line in r.stdout.splitlines():
        if line.startswith('("'): recs.append(line.strip())
        elif recs and line.startswith(' ') and line.strip(): recs[-1] += ' ' + line.strip()
    for rec in recs:
        t = ast.literal_eval(rec.replace('true', 'True').replace('false', 'False'))
        out[t[0]] = tuple(t[1:])
    if r.returncode != 0 or not out:
        print(r.stdout[-1500:]); print(r.stderr[-1500:])
        return {}
    return out


def test_lean():
    plats = {}
    for f, r, w, bo, to, L, _, _ in stored_plats(): plats.setdefault(str((w, bo, to)), (w, bo, to, L))
    for k, w in bridge_plats().items(): plats.setdefault(str((w, mj.STD4, mj.STD4)), (w, mj.STD4, mj.STD4, 4))
    for k, (w, bo, to, L, _) in cached_plats().items(): plats.setdefault(str((w, bo, to)), (w, bo, to, L))
    for p in random_plats(21, 40, 4, 8): plats.setdefault(str(p[:3]), p)
    plats = list(plats.values())
    lib = os.path.join(ROOT, 'lean', '.lake', 'build', 'lib', 'lean', 'JonesRec', 'Recon', 'Le', 'StatesP.olean')
    states = os.path.isfile(lib)
    lp = lambda xs: '[%s]' % ', '.join('(%d, %d)' % tuple(x) for x in xs)
    src = ['import JonesRec.Engine.Plat.Data'] + (['import JonesRec.Recon.Le.StatesP'] if states else []) + \
          ['', 'open JonesRec.Engine JonesRec.Engine.Plat', '']
    for i, (w, bo, to, L) in enumerate(plats):
        P = '(⟨%d, %s, %s, %s⟩ : Plat)' % (L // 2, list(w), lp(bo), lp(to))
        src.append('#eval ("p%d", platComponents %s, platWrithe %s, platAnti %s, loopsBT %s, letterSum %s, decide (IsPlatKnot %s)%s)'
                   % (i, P, P, P, P, P, P, (', JonesRec.Recon.Le.platSA %s, JonesRec.Recon.Le.platSB %s' % (P, P)) if states else ''))
    LV = lean_values('\n'.join(src) + '\n')
    if LV == {} and states:    # StatesP.lean built but not importable (being rebuilt): compare the plat data alone
        print('  (Recon/Le/StatesP.lean did not import: platSA / platSB not compared)')
        states = False
        src = [l for l in src if 'StatesP' not in l]
        src = [l.split(', JonesRec.Recon.Le.platSA')[0] + ')' if 'JonesRec.Recon.Le.platSA' in l else l for l in src]
        LV = lean_values('\n'.join(src) + '\n')
    if LV is None:
        check('Lean plat data: toolchain and built library present', False, 'lean_toolchain() is None'); return
    bad = []
    for i, (w, bo, to, L) in enumerate(plats):
        comps = mj.plat_traverse(w, bo, to, L)[0]
        py = (comps, mj.plat_writhe_general(w, bo, to, L), mj.plat_anti(w, bo, to, L), mj.loops_bt(bo, to, L),
              exponent_sum(w), mj.is_plat_knot(w, bo, to, L))
        if states: py += (mj.plat_sA(w, bo, to, L), mj.plat_sB(w, bo, to, L))
        if LV.get('p%d' % i) != py: bad.append((i, LV.get('p%d' % i), py))
    check('Lean platComponents, platWrithe, platAnti, loopsBT, letterSum, IsPlatKnot = Python', not bad and len(LV) == len(plats),
          '%d plats%s' % (len(plats), '' if not bad else ' ' + str(bad[:3])))
    if states: check('Lean platSA / platSB (Recon/Le/StatesP.lean) = plat_sA / plat_sB', not bad, '%d plats' % len(plats))
    else: print('  (Recon/Le/StatesP.lean is not built: platSA / platSB not compared)')


# The fixed plats of lean/JonesRec/Recon/CheckPlat.lean: label -> (word, bottom, top, L); the source of the knots.
STD4L = [[1, 2], [3, 4]]
CHECK_P = {'4_1': ([2, 2, -1, 2], STD4L, STD4L, 4), '5_2': ([2, 2, -1, -1, 2], STD4L, STD4L, 4),
           '6_1': ([2, 2, 2, 2, -1, 2], STD4L, STD4L, 4), '7_7': ([2, 2, -1, 2, -1, 2, 2], STD4L, STD4L, 4),
           '8_9': ([2, 2, 2, -1, 2, -1, -1, 2], STD4L, STD4L, 4),
           '9_42': ([1, -4, -3, 5, -3, -4, -4, 3, -2], [[1, 4], [2, 3], [5, 6]], [[1, 2], [3, 4], [5, 6]], 6),
           '8_5n': ([-1, 2, 2, 2, -1, 2, 2, 2], mj.nested_pairing(3), mj.nested_pairing(3), 6),
           'link': ([-1, 5], [[1, 4], [2, 3], [5, 6]], [[1, 4], [2, 3], [5, 6]], 6),
           'cross': ([2], [[1, 3], [2, 4]], STD4L, 4)}
CHECK_P_SOURCE = {'4_1': 'skein/fixtures/4_1_cjones.json', '5_2': 'skein/fixtures/5_2_cjones.json', '6_1': 'skein/fixtures/6_1_cjones.json',
                  '7_7': 'skein/fixtures/ladder_7_7_cjones.json', '8_9': 'skein/fixtures/8_9_cjones.json', '9_42': 'skein/fixtures/ladder_9_42_cjones.json',
                  '8_5n': 'skein/fixtures/8_5_cjones.json'}


def is_plat(word, bottom, top, L):
    """Lean's IsPlat (Engine/Plat/Data.lean): b = L/2 >= 1, letters in 1..L-1, both pairings IsNCPairing (L/2 pairs and
    planOf succeeds, plat_cup_plan)."""
    return L >= 2 and L % 2 == 0 and all(1 <= abs(l) <= L - 1 for l in word) and \
        all(2 * len(p) == L and mj.plat_cup_plan(p, L) is not None for p in (bottom, top))


def test_check_plat():
    """The records of Recon/CheckPlat.lean against the Python mirrors."""
    from test_sharp import lean_records
    r, LV = lean_records('JonesRec/Recon/CheckPlat.lean')
    if r.returncode != 0 or not all(k in LV for k in CHECK_P):
        check('plat mirrors vs Lean (CheckPlat.lean)', False, 'the Lean file did not run: %s' % (r.stdout[-300:] + r.stderr[-300:]))
        return
    pairs = lambda p: [list(q) for q in p]
    load = lambda f: json.load(open(os.path.join(ROOT, f)))
    p942 = load(CHECK_P_SOURCE['9_42']).get('plat') or {}
    src_ok = all(load(f)['word'] == CHECK_P[k][0] for k, f in CHECK_P_SOURCE.items()) \
        and p942.get('bottom') == CHECK_P['9_42'][1] and p942.get('top') == CHECK_P['9_42'][2]
    same_input = all(LV[k][0] == L // 2 and LV[k][1] == w and pairs(LV[k][2]) == bo and pairs(LV[k][3]) == to
                     for k, (w, bo, to, L) in CHECK_P.items())
    check('CheckPlat.lean: every record printed, the plats are the stored words and pairings', src_ok and same_input,
          '%d records' % len(CHECK_P))
    keys = ('IsPlat', 'IsPlatKnot', 'PlatParity', 'platWrithe', 'platAnti', 'loopsBT', '|Eword|', 'platSA', 'platSB',
            'leLoP', 'leHiP', 'qLoP', 'qHiP', 'jonesRadiusP', 'crude window', 'platGenOrder', 'log2 crude', 'log2 lin',
            'Markov window')
    mism = {k: [] for k in keys}; cases = plats = 0; rows_all = []
    for name, (w, bo, to, L) in CHECK_P.items():
        _, _, _, _, isp, isk, par, wr, anti, loops, elen, sA, sB, rows = LV[name]
        pisp = is_plat(w, bo, to, L)
        for key, lv, pv in (('IsPlat', isp, pisp), ('IsPlatKnot', isk, pisp and mj.is_plat_knot(w, bo, to, L))):
            if lv != pv: mism[key].append((name, lv, pv))
        if not pisp:                             # refused: only the scope flags mean anything, and plat_eword refuses
            try: mj.plat_eword(bo, to, L); mism['|Eword|'].append((name, 'not refused'))
            except ValueError: pass
            continue
        plats += 1
        pwr = mj.plat_writhe_general(w, bo, to, L); panti = mj.plat_anti(w, bo, to, L); E = mj.plat_eword(bo, to, L)
        for key, lv, pv in (('PlatParity', par, (pwr + panti + len(E) + 1) % 2 == 0), ('platWrithe', wr, pwr),
                            ('platAnti', anti, panti), ('loopsBT', loops, mj.loops_bt(bo, to, L)), ('|Eword|', elen, len(E)),
                            ('platSA', sA, mj.plat_sA(w, bo, to, L)), ('platSB', sB, mj.plat_sB(w, bo, to, L))):
            if lv != pv: mism[key].append((name, lv, pv))
        if isk and par != mj.plat_parity(w, bo, to, L): mism['PlatParity'].append((name, 'loops form', par))
        for n, loA, hiA, qLo, qHi, R, go, lg, lgl in rows:
            cases += 1; rows_all.append((name, n, loA, hiA, qLo, qHi))
            ploA, phiA = mj.le_window_p(w, bo, to, L, n); pq = mj.le_window_q(ploA, phiA)
            for key, lv, pv in (('leLoP', loA, ploA), ('leHiP', hiA, phiA), ('qLoP', qLo, pq[0]), ('qHiP', qHi, pq[1]),
                                ('jonesRadiusP', R, mj.plat_radius(w, bo, to, L, n)),
                                ('crude window', (-(R // 4), R // 4), mj.crude_window_p(w, bo, to, L, n)),
                                ('platGenOrder', go, mj.lean_generic_K(n, L // 2)),
                                ('log2 crude', lg, (2 * mj.lean_coeff_bound_p(w, bo, to, L, n, 'crude')).bit_length() - 1),
                                ('log2 lin', lgl, (2 * mj.lean_coeff_bound_p(w, bo, to, L, n, 'lin')).bit_length() - 1)):
                if lv != pv: mism[key].append((name, n, lv, pv))
            if name == '8_5n' and (loA, hiA) != mj.le_window_m(w, 3, n): mism['Markov window'].append((name, n))
    for key in keys:
        bad = mism[key]
        unit = '%d plats' % len(CHECK_P) if key in ('IsPlat', 'IsPlatKnot') else \
               '%d plats' % plats if key in ('PlatParity', 'platWrithe', 'platAnti', 'loopsBT', '|Eword|', 'platSA', 'platSB') \
               else '8_5 nested, %d colours' % len(rows) if key == 'Markov window' else '%d (plat, n) cases' % cases
        check('Lean vs Python: %s' % key, not bad, unit if not bad else str(bad[:3]))
    check('the fixed cases: b = 2, 3, a link, a refusal, parity false on the link, qLoP > 0 and < 0, ends off multiples of 4',
          {LV[k][0] for k in CHECK_P} == {2, 3} and LV['link'][4] and not LV['link'][5] and not LV['link'][6]
          and not LV['cross'][4] and any(q[4] > 0 for q in rows_all) and any(q[4] < 0 for q in rows_all)
          and any(q[2] % 4 or q[3] % 4 for q in rows_all))


def lean_failed_labels(text, labels):
    """Run a lean_check_source file with `lean` (no lake): the set of labels whose theorem failed, or None if the file
    failed before its first theorem."""
    import re
    lean, ldir, lpath = mj.lean_toolchain()
    tmp = tempfile.mkdtemp(prefix='test_plat_cert_lean_'); path = os.path.join(tmp, 'RunCheck.lean')
    open(path, 'w').write(text)
    try: r = subprocess.run([lean, path], cwd=ldir, capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=lpath))
    finally: shutil.rmtree(tmp, ignore_errors=True)
    failed = set()
    for mt in re.finditer(r':(\d+):\d+: error', r.stdout + r.stderr):
        owner = [lab for start, lab in labels if start <= int(mt.group(1))]
        if not owner: return None
        failed.add(owner[-1])
    return failed


# --certify on plats: (name, argv, stored file, plat (word, bottom, top, L))
CERTIFY_P = [('4_1 as a 4-plat', ['--bridge', '4_1', '--nmax', '12'], 'skein/fixtures/4_1_cjones.json', CHECK_P['4_1']),
             ('9_42 as its stored 6-plat', ['--plat2b', '9_42', '--nmax', '6'], 'skein/fixtures/ladder_9_42_cjones.json', CHECK_P['9_42']),
             ('9_42 by explicit pairings', ['--plat', '1 -4 -3 5 -3 -4 -4 3 -2', '--bottom', '1 4, 2 3, 5 6',
                                            '--top', '1 2, 3 4, 5 6', '--nmax', '6'], 'skein/fixtures/ladder_9_42_cjones.json', CHECK_P['9_42'])]


def test_certify_p():
    """--certify on the plat routes: pipeline_sound_sharpP (stage C2); pipeline_sound_q_leP (stage C1) as the fallback."""
    from functools import reduce
    prod = lambda l: reduce(lambda x, y: x * y, l, 1)
    # the tables and the scope mirrors, in process
    check('CERT_THEOREMS_P: pipeline_sound_sharpP (le, lin), pipeline_sound_q_leP (le, crude), pipeline_sound_q_crudeP',
          mj.CERT_THEOREMS_P == {('le', 'lin'): 'pipeline_sound_sharpP', ('le', 'crude'): 'pipeline_sound_q_leP',
                                 ('crude', 'crude'): 'pipeline_sound_q_crudeP'}
          and mj.plat_sharp_available()
          and mj.cert_theorem('le', plat=True) == 'pipeline_sound_sharpP' and mj.cert_level('le', plat=True) == 'lin'
          and mj.cert_theorem('le', 'crude', plat=True) == 'pipeline_sound_q_leP'
          and mj.cert_theorem('crude', plat=True) == 'pipeline_sound_q_crudeP' and mj.cert_theorem('sym', plat=True) is None
          and mj.cert_theorem('le') == 'pipeline_sound_sharp' and mj.cert_theorem('le', nested=True) == 'pipeline_sound_sharpM')
    # the stage-C1 fallback when Recon/SharpSoundP.lean is missing: the plat table less its 'lin' entries
    saved = mj.plat_sharp_available
    try:
        mj.plat_sharp_available = lambda: False
        fb = (mj.cert_theorems(plat=True) == {('le', 'crude'): 'pipeline_sound_q_leP', ('crude', 'crude'): 'pipeline_sound_q_crudeP'}
              and mj.cert_level('le', plat=True) == 'crude' and mj.cert_theorem('le', plat=True) == 'pipeline_sound_q_leP'
              and mj.lean_check_imports_p()[0] == 'JonesRec.Recon.Plat.QSound'
              and mj.cert_theorem('le') == 'pipeline_sound_sharp' and mj.cert_theorem('le', nested=True) == 'pipeline_sound_sharpM')
    finally:
        mj.plat_sharp_available = saved
    check('without Recon/SharpSoundP.lean: stage C1 (crude, pipeline_sound_q_leP, Plat/QSound import); braids unchanged',
          fb and mj.lean_check_imports_p()[0] == 'JonesRec.Recon.SharpSoundP')
    plats = [p for p in random_plats(5, 300, 4, 7)] + [v for v in CHECK_P.values()] + \
            [(w, bo, to, L) for w, bo, to, L, _ in cached_plats().values()]
    bad = [p for p in plats if mj.is_plat(*p) != is_plat(*p)
           or (is_plat(*p) and mj.plat_scope(*p) != (mj.is_plat_knot(*p) and mj.plat_parity_lean(*p)))
           or (is_plat(*p) and mj.is_plat_knot(*p) and mj.plat_parity_lean(*p) != mj.plat_parity(*p))]
    nk = sum(1 for p in plats if is_plat(*p) and mj.is_plat_knot(*p))
    check('is_plat = IsPlat mirror; plat_scope = knot and PlatParity; PlatParity (Eword form) = the loops form on knots',
          not bad and nk > 100 and all(mj.plat_scope(*p) for p in plats if is_plat(*p) and mj.is_plat_knot(*p)),
          '%d plats, %d knots%s' % (len(plats), nk, '' if not bad else ' ' + str(bad[:2])))
    check('generic_K(N, b) >= platGenOrder b n, b = 2..6, N <= 40',
          all(mj.generic_K(N, b) >= mj.lean_generic_K(N - 1, b) == b * (N - 1) + 1 for b in range(2, 7) for N in range(1, 41)))
    w, bo, to, L = CHECK_P['9_42']; pres = {'bottom': bo, 'top': to, 'writhe': 1}; n = 3
    K = mj.generic_K(n + 1, 3); B = mj.lean_coeff_bound_p(w, bo, to, L, n, 'lin'); ps = mj.cert_primes_for(B)
    psC = mj.cert_primes_for(mj.lean_coeff_bound_p(w, bo, to, L, n, 'crude'))
    cert = lambda **kw: mj.certificate(**dict(dict(word=w, m=6, route='plat2b', n=n, window_kind='le', generic_K=K,
                                                   primes_used=ps, hval=True, engine_ok=True, pres=pres), **kw))[0]
    lw, lbo, lto, _ = CHECK_P['link']
    check('certificate(plat): 9_42 certified; each condition can fail',
          cert() and cert(word=[2, 2, -1, 2], m=4, route='plat', pres=None, primes_used=mj.cert_primes_for(
              mj.lean_coeff_bound_p([2, 2, -1, 2], mj.STD4, mj.STD4, 4, n, 'lin')), generic_K=mj.generic_K(n + 1, 2))
          and len(ps) < len(psC) and not cert(level='crude') and cert(level='crude', primes_used=psC)
          and not cert(word=lw, pres={'bottom': lbo, 'top': lto, 'writhe': 0})
          and not cert(pres={'bottom': [[1, 3], [2, 4], [5, 6]], 'top': to, 'writhe': 1})
          and not cert(pres=dict(pres, writhe=3)) and not cert(word=[1, 1, 1], m=2, pres={'bottom': [[1, 2]], 'top': [[1, 2]], 'writhe': 3})
          and not cert(generic_K=3 * n) and cert(generic_K=3 * n + 1) and not cert(primes_used=ps[:-1])
          and not cert(primes_used=ps + ps[:1]) and not cert(hval=False) and not cert(engine_ok=False)
          and not cert(window_kind='sym') and not cert(window_kind='crude') and cert(window_kind='crude', primes_used=psC),
          '%d primes (crude %d), generic_K %d >= platGenOrder %d' % (len(ps), len(psC), K, 3 * n + 1))
    check('certify_window_p: [qLoP, qHiP] = le_window_q(le_window_p); crude = [-(R/4), R/4]',
          all(mj.certify_window_p(*p, n) == mj.le_window_q(*mj.le_window_p(*p, n))
              and mj.certify_window_p(*p, n, 'crude') == (-(mj.plat_radius(*p, n) // 4), mj.plat_radius(*p, n) // 4)
              for k, p in CHECK_P.items() if k not in ('link', 'cross') for n in range(8)))
    # the per-run Lean check with plat
    if mj.lean_toolchain() is None:
        check('per-run Lean check: toolchain and built library present', False, 'lean_toolchain() is None'); return
    pm = lambda p, n, lv='lin': mj.cert_primes_for(mj.lean_coeff_bound_p(*p, n, lv))
    P942 = CHECK_P['9_42']; wr = mj.plat_writhe_general(*P942)
    good = {n: ('le',) + mj.certify_window_p(*P942, n) + (pm(P942, n),) for n in (1, 3, 6)}
    src = mj.lean_check_source(w, good, plat=(bo, to, L, wr))[0]
    lit = '(⟨3, [1, -4, -3, 5, -3, -4, -4, 3, -2], [(1, 4), (2, 3), (5, 6)], [(1, 2), (3, 4), (5, 6)]⟩ : JonesRec.Engine.Plat)'
    check('lean_check_source(plat): SharpSoundP, IsPlatKnot, PlatParity, platWrithe, qLoP, jonesCoeffBoundLinP, pipeline_sound_sharpP',
          'import JonesRec.Recon.SharpSoundP' in src and 'IsPlatKnot %s' % lit in src and 'PlatParity %s' % lit in src
          and 'platWrithe %s = 1' % lit in src and 'qLoP %s 3 = ' % lit in src and 'qHiP %s 3 = ' % lit in src
          and '2 * jonesCoeffBoundLinP %s 3 < ' % lit in src and '@pipeline_sound_sharpP;' in src and 'Crude' not in src
          and 'q_leP' not in src)
    check('lean_check_run(plat): the genuine cases prove', mj.lean_check_run(w, good, plat=(bo, to, L, wr)) == {1: True, 3: True, 6: True})
    goodC = {n: ('le',) + mj.certify_window_p(*P942, n) + (pm(P942, n, 'crude'),) for n in (1, 3, 6)}
    srcC = mj.lean_check_source(w, goodC, 'crude', plat=(bo, to, L, wr))[0]
    check('lean_check_run(plat, level crude): stage C1 still proves (jonesCoeffBoundCrudeP, pipeline_sound_q_leP)',
          '2 * jonesCoeffBoundCrudeP %s 3 < ' % lit in srcC and '@pipeline_sound_q_leP;' in srcC
          and mj.lean_check_run(w, goodC, 'crude', plat=(bo, to, L, wr)) == {1: True, 3: True, 6: True})
    lo, hi = good[3][1:3]
    bad = {1: good[1], 3: ('le', lo, hi + 1, good[3][3]), 6: good[6][:3] + (good[6][3][:-1],)}
    check('lean_check_run(plat): a wrong window, too few primes fail only their colour',
          mj.lean_check_run(w, bad, plat=(bo, to, L, wr)) == {1: True, 3: False, 6: False})
    check('lean_check_run(plat): a wrong writhe fails every colour',
          mj.lean_check_run(w, good, plat=(bo, to, L, wr + 2)) == {1: False, 3: False, 6: False})
    Pl = CHECK_P['link']; lcase = {1: ('le',) + mj.certify_window_p(*Pl, 1) + (pm(Pl, 1),)}
    text, labels = mj.lean_check_source(lw, lcase, plat=(lbo, lto, 6, mj.plat_writhe_general(*Pl)))
    failed = lean_failed_labels(text, labels)
    check('the Lean check of a link: IsPlatKnot and PlatParity fail, the rest proves; the colour fails',
          failed == {'knot', 'parity'} and mj.lean_check_run(lw, lcase, plat=(lbo, lto, 6, mj.plat_writhe_general(*Pl))) == {1: False},
          str(failed))
    # end to end
    tmp = tempfile.mkdtemp(prefix='test_plat_cert_certify_')
    try:
        for name, argv, f, (w, bo, to, L) in CERTIFY_P:
            out = os.path.join(tmp, 'c.json'); r = run_main(argv + ['--certify', '--out', out])
            d = json.load(open(out)) if r.returncode == 0 and os.path.exists(out) else {}
            if os.path.exists(out): os.remove(out)
            V = d.get('values', {}); S = json.load(open(os.path.join(ROOT, f)))['values']
            Nmax = int(argv[argv.index('--nmax') + 1]); ok = len(V) == Nmax; bad = []
            for N in range(1, Nmax + 1):
                e = V.get(str(N), {}); n = N - 1
                if not e: ok = False; continue
                B = mj.lean_coeff_bound_p(w, bo, to, L, n, 'lin'); used = e['primes_used']
                this = (e.get('certified') is True and e.get('lean_checked') is True
                        and e.get('cert_theorem') == 'pipeline_sound_sharpP'
                        and e.get('cert_bound_level') == 'lin' and 'cert_fallback' not in e
                        and e['window'] == list(mj.certify_window_p(w, bo, to, L, n)) and e['window_kind'] == 'le'
                        and e['generic_K'] >= mj.lean_generic_K(n, L // 2) and prod(used) > 2 * B
                        and (len(used) == 1 or prod(used[:-1]) <= 2 * B)
                        and e['bound_bits'] == (2 * B).bit_length() and all(e['cert_conditions'].values())
                        and e['engine']['closure'] == 'plat_closure_sparse (direct 6j)'
                        and e['engine'].get('plat_sixj') == 'direct' and e['backend'] == 'numpy'
                        and e['J_normalised_q'] == S[str(N)]['J_normalised_q'])
                if not this: bad.append(N)
                ok &= this
            pr = d.get('presentation', {})
            ok &= pr.get('kind') == 'plat' and pr.get('L') == L and pr.get('knot') is True and pr.get('bottom') == bo
            check('--certify %s, N <= %d: pipeline_sound_sharpP, Lean-checked, = stored' % (name, Nmax), ok,
                  '' if ok else 'colours %s; %s' % (bad, r.stdout[-300:] + r.stderr[-300:]))
        # the engine that runs is the sparse plat engine with direct families, at every call
        out = os.path.join(tmp, 'spy.json')
        spy = ('_pcs = plat_closure_sparse\n'
               'def plat_closure_sparse(mp, word, b, n, bottom=None, top=None, direct=None):\n'
               '    assert direct is True, "not the direct families"\n'
               '    return _pcs(mp, word, b, n, bottom, top, direct)\n'
               'def plat_closure_general(*a, **k): raise AssertionError("the dense engine ran")\n'
               'def plat_closure_fast(*a, **k): raise AssertionError("plat_closure_fast ran")')
        es = []
        for argv in (['--bridge', '4_1'], ['--plat2b', '9_42']):
            r = run_main(argv + ['--nmin', '3', '--nmax', '3', '--certify', '--out', out], patch=spy)
            es.append(json.load(open(out))['values']['3'] if r.returncode == 0 and os.path.exists(out) else {})
            if os.path.exists(out): os.remove(out)
        check('the engine that runs: sparse plat engine, direct 6j families (4-plat and 6-plat)',
              all(e.get('certified') is True for e in es), '' if all(es) else r.stderr[-300:])
        # the stage-C1 fallback: Recon/SharpSoundP.lean missing (plat_sharp_available false), recorded per colour
        out = os.path.join(tmp, 'c1.json')
        r = run_main(['--bridge', '4_1', '--nmin', '4', '--nmax', '5', '--certify', '--out', out],
                     patch='plat_sharp_available = lambda: False\n'
                           '_lcs = lean_check_source\n'
                           'def lean_check_source(*a, **k):\n'
                           '    t, l = _lcs(*a, **k)\n'
                           '    assert "import JonesRec.Recon.Plat.QSound" in t and "SharpSoundP" not in t, "not the C1 import"\n'
                           '    return t, l')
        V = json.load(open(out))['values'] if r.returncode == 0 and os.path.exists(out) else {}
        if os.path.exists(out): os.remove(out)
        S = json.load(open(os.path.join(ROOT, 'skein/fixtures/4_1_cjones.json')))['values']; p41 = CHECK_P['4_1']
        ok = len(V) == 2 and all(
            e.get('certified') is True and e.get('lean_checked') is True and e.get('cert_theorem') == 'pipeline_sound_q_leP'
            and e.get('cert_bound_level') == 'crude' and 'SharpSoundP.lean missing' in e.get('cert_fallback', '')
            and e['primes_used'] == mj.cert_primes_for(mj.lean_coeff_bound_p(*p41, int(N) - 1, 'crude'))
            and e['bound_bits'] == (2 * mj.lean_coeff_bound_p(*p41, int(N) - 1, 'crude')).bit_length()
            and e['J_normalised_q'] == S[N]['J_normalised_q'] for N, e in V.items()) \
            and 'stage C1' in r.stdout and 'falling back to stage C1' in r.stderr
        check('fallback: without SharpSoundP.lean --certify is stage C1 (pipeline_sound_q_leP), recorded', ok,
              '' if ok else r.stdout[-300:] + r.stderr[-300:])
        # refusals
        link = ['--plat', '-1 5', '--bottom', '1 4, 2 3, 5 6', '--top', '1 4, 2 3, 5 6', '--nmax', '2', '--certify']
        refusals = [('a link (two components)', run_main(link), 'IsPlatKnot'),
                    ('a crossing pairing', run_main(['--plat', '2', '--bottom', '1 3, 2 4', '--nmax', '2', '--certify']), 'IsPlat'),
                    ('a 2-plat', run_main(['--plat', '1 1 1', '--bottom', '1 2', '--nmax', '2', '--certify']), '2-plat'),
                    ('a failing plat parity', run_main(['--bridge', '4_1', '--nmax', '2', '--certify'],
                                                       patch='plat_parity_lean = lambda *a: False'), 'PlatParity'),
                    ('a non-numpy backend (MJ_BACKEND=cupy_sim)', run_main(['--bridge', '4_1', '--nmax', '2', '--certify'],
                                                                           env={'MJ_BACKEND': 'cupy_sim'}), 'MJ_BACKEND=cupy_sim'),
                    ('the recurrence 6j families (MJ_PLAT_SIXJ=fast)', run_main(['--plat2b', '9_42', '--nmax', '2', '--certify'],
                                                                                 env={'MJ_PLAT_SIXJ': 'fast'}), 'recurrence'),
                    ('--sym-window', run_main(['--bridge', '4_1', '--nmax', '2', '--certify', '--sym-window']), '--sym-window')]
        for name, r, why in refusals:
            okr = r.returncode == 2 and why in r.stderr and 'N=' not in r.stdout
            check('--certify refused: %s' % name, okr, '' if okr else r.stdout[-200:] + r.stderr[-200:])
        # a failing Lean check leaves the colour uncertified
        out2 = os.path.join(tmp, 'bad.json')
        r = run_main(['--bridge', '4_1', '--nmin', '3', '--nmax', '3', '--certify', '--out', out2],
                     patch='_lcs = lean_check_source\n'
                           'lean_check_source = lambda w, c, level=None, m=None, plat=None: '
                           '_lcs(w, {n: (k, lo, hi + 1, p) for n, (k, lo, hi, p) in c.items()}, level, m, plat)')
        e = json.load(open(out2))['values']['3'] if os.path.exists(out2) else {}
        ok = (r.returncode == 0 and e.get('lean_checked') is False and e.get('certified') is False and e.get('cert_theorem') is None
              and 'FAILED at N = [3]' in r.stdout)
        check('a failing Lean check makes the plat colour uncertified', ok, '' if ok else r.stdout[-300:])
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    # the certified prime counts (31-bit primes, prod p > 2 jonesCoeffBoundLinP), against the crude bound of stage C1
    cnt = lambda k, N, lv: len(mj.cert_primes_for(mj.lean_coeff_bound_p(*CHECK_P[k], N - 1, lv)))
    for k in ('4_1', '7_7', '8_9', '9_42'):
        print('    certified primes, %s %s' % (k, ' '.join('N=%d: %d (crude %d)' % (N, cnt(k, N, 'lin'), cnt(k, N, 'crude'))
                                                         for N in (10, 20, 30))))
    check('certified prime counts (sharp): 4_1 2/5/7, 7_7 4/7/11, 8_9 4/8/13, 9_42 5/10/14 at N = 10/20/30',
          [cnt(k, N, 'lin') for k in ('4_1', '7_7', '8_9', '9_42') for N in (10, 20, 30)]
          == [2, 5, 7, 4, 7, 11, 4, 8, 13, 5, 10, 14]
          and [cnt(k, N, 'crude') for k in ('4_1', '9_42') for N in (10, 20, 30)] == [19, 79, 180, 42, 175, 401])


if __name__ == '__main__':
    print('data:'); test_data()
    print('eword:'); test_eword()
    print('windows:'); test_windows()
    print('mirror:'); test_mirror()
    print('cli:'); test_cli()
    if '--skip-lean' not in sys.argv:
        print('lean:'); test_lean()
        print('checkplat:'); test_check_plat()
        print('certify-p:'); test_certify_p()
    print('\n%s' % ('all plat checks pass' if not fails else 'FAILED: ' + ', '.join(fails)))
    sys.exit(1 if fails else 0)
