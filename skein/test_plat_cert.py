"""The plat routes of skein/modjones.py on the way to certification: the plat data, the engine mirror and the plat
window and bound mirrors (plats on 2b strands with any non-crossing cups and caps; route 'plat' = the two-bridge
4-plat, route 'plat2b' = a spherogram 2b-plat).  No plat run is certified yet: the checks below are what a certified
plat run will rest on, on the Python side.

  data        plat_writhe_general (the orientation walk, Lean's platWrithe) = plat_writhe on every stored 4-plat and
              every BRIDGE entry, = the recorded (spherogram) writhe on the stored 6-plat and on every entry of
              out/bridge_presentations.json; all of them are plat knots (is_plat_knot); plat_anti and loops_bt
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
              bound (n+1)^(b-1) 3^(n|w|) (numerics: not proved), which is at most the crude one
              3^(|w| n^2) 4^((L-1) n) 2^(n |Eword|); the crude radius and bound by their formulas on 9_42
  mirror      the engine mirror: the sparse plat engine with the direct 6j families (Lean's EngineP) equals
              plat_closure_fast bit for bit on every stored 4-plat word at N = 1..8 (64 points each); residue_values
              with ENGINE_MIRROR gives the same values; with ENGINE_MIRROR every plat closure (route 'plat', 'plat2b'
              and a nested Markov closure) is plat_closure_sparse with direct=True and plat_closure_fast never runs,
              closure_engine names it, engine_pinned(plat=True) needs it
  cli         --engine-mirror: --bridge 4_1 (N <= 6) and --plat2b 9_42 (N <= 4) equal the stored runs and record the
              sparse direct engine; the 3-strand engine is kept for a 3-braid; refused: --certify on --bridge and on
              --plat2b (the plat theorems are not proved: CERT_THEOREMS_P is empty), --engine-mirror with
              MJ_PLAT_SIXJ=fast or --slow, a --plat2b presentation whose recorded writhe is not the walk's; the --out
              file records the plat data (writhe_walk, anti, loops_bt, sA, sB, eword)
  lean        (skipped with --skip-lean, or without the built library) Lean's platComponents, platWrithe, platAnti,
              loopsBT, letterSum and IsPlatKnot (Engine/Plat/Data.lean) against the Python on every stored and cached
              plat, the BRIDGE 4-plats and random plats; Lean's platSA / platSB (Recon/Le/StatesP.lean) against
              plat_sA / plat_sB when that module is built

    sage -python skein/test_plat_cert.py [--skip-lean]
"""
import sys, os, json, glob, random, itertools, subprocess, tempfile, shutil, ast
from collections import Counter
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'skein'))
import numpy as np
import modjones as mj

fails = []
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
    for f in sorted(glob.glob(os.path.join(ROOT, 'out', '**', '*_cjones*.json'), recursive=True)):
        d = json.load(open(f)); r = d.get('route')
        if r not in ('plat', 'plat2b') or not d.get('word'): continue
        bo, to, L = mj.plat_pairings(d['word'], d['strands'], r, d.get('plat'))
        out.append((os.path.relpath(f, ROOT), r, d['word'], bo, to, L, (d.get('plat') or {}).get('writhe'), d['values']))
    return out


def cached_plats():
    """{knot: (word, bottom, top, L, spherogram writhe)} of out/bridge_presentations.json."""
    bp = json.load(open(os.path.join(ROOT, 'out', 'bridge_presentations.json')))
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
    check('bridge_presentations.json: knots, walk writhe = spherogram writhe', not bad, '%d entries%s' % (len(C), '' if not bad else ' ' + str(bad)))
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
          '%d colours; numerics, not proved%s' % (tot, '' if not badb else ' ' + str(badb[:4])))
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
    check('no plat theorem yet: CERT_THEOREMS_P empty; certificate() refuses the plat routes',
          mj.CERT_THEOREMS_P == {} and not mj.certificate([2, 2, -1, 2], 4, 'plat', 2, 'le', 99, mj.cert_primes(4), True, True)[0]
          and not mj.certificate([2, 2, -1, 2], 4, 'plat', 2, 'le', 99, mj.cert_primes(4), True, True, nested=True)[0])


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
        r, d, same = run_and_load(['--bridge', '4_1', '--nmax', '6', '--engine-mirror'], 'b41.json', 'out/4_1_cjones.json')
        eng = d and d['values']['6']['engine']
        check('--engine-mirror --bridge 4_1, N <= 6 = the stored run, sparse direct engine',
              same and eng['closure'] == 'plat_closure_sparse (direct 6j)' and eng.get('engine_mirror') is True
              and d['values']['6']['certified'] is False, r.stderr[-300:] if not same else '')
        pr = d and d['presentation']
        check('the --out file records the plat data', pr is not None and pr.get('writhe_walk') == 0 and pr.get('anti') == 3
              and pr.get('loops_bt') == 2 and pr.get('sA') == 3 and pr.get('sB') == 3 and pr.get('eword') == 2, str(pr))
        r, d, same = run_and_load(['--plat2b', '9_42', '--nmax', '4', '--engine-mirror'], 'p942.json', 'out/ladder/9_42_cjones.json')
        check('--engine-mirror --plat2b 9_42, N <= 4 = the stored run, sparse direct engine',
              same and d['values']['4']['engine']['closure'] == 'plat_closure_sparse (direct 6j)', r.stderr[-300:] if not same else '')
        r, d, same = run_and_load(['--bridge', '4_1', '--nmax', '4'], 'b41f.json', 'out/4_1_cjones.json')
        check('without the mirror --bridge still runs plat_closure_fast', same and d['values']['4']['engine']['closure'] == 'plat_closure_fast')
        r = run_main(['--braid', '1 -2 1 -2', '--strands', '3', '--nmax', '2', '--engine-mirror'])
        check('--engine-mirror on a 3-braid keeps the 3-strand engine', r.returncode == 0 and 'markov_closure_fast' in r.stdout,
              r.stderr[-200:])
        fake = ("import types as _t, sys as _s\n_m = _t.ModuleType('bridgepres')\n"
                "_m.bridge_presentation = lambda name: ([1, -4, -3, 5, -3, -4, -4, 3, -2], [[1, 4], [2, 3], [5, 6]], "
                "[[1, 2], [3, 4], [5, 6]], 3, 3)\n_s.modules['bridgepres'] = _m")
        refusals = [('--certify --bridge 4_1', run_main(['--bridge', '4_1', '--nmax', '2', '--certify']), 'CERT_THEOREMS_P is empty'),
                    ('--certify --plat2b 9_42', run_main(['--plat2b', '9_42', '--nmax', '2', '--certify']), 'not certifiable yet'),
                    ('--certify --bridge 4_1 --engine-mirror', run_main(['--bridge', '4_1', '--nmax', '2', '--certify', '--engine-mirror']),
                     'not certifiable yet'),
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


if __name__ == '__main__':
    print('data:'); test_data()
    print('eword:'); test_eword()
    print('windows:'); test_windows()
    print('mirror:'); test_mirror()
    print('cli:'); test_cli()
    if '--skip-lean' not in sys.argv:
        print('lean:'); test_lean()
    print('\n%s' % ('all plat checks pass' if not fails else 'FAILED: ' + ', '.join(fails)))
    sys.exit(1 if fails else 0)
