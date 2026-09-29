"""The layer of skein/modjones.py that ties a run to the Lean theorems of lean/JonesRec/Recon: Le's centred window,
the point filter, the run certificate and its runtime checks, and the CRT lift.

  window      every stored colour of a 3-strand knot word (route markov, the Lean scope) lies in Le's centred
              q-window, and for the alternating 8_5 and 8_10 both ends are attained at every colour; the same
              formula on the closure actually evaluated contains every stored plat, 2b-plat and 2-strand colour
              (a heuristic there: Lean says nothing about those routes)
  filter      the divisor test accepts exactly the points of the plain loop over k, the accepted points satisfy
              EngineGeneric ([k] != 0 for k <= 3n+1, computed directly) and a^4 != 1, and their q are distinct --
              at p = 7681, where p - 1 has many small divisors, as well as at the engine's primes
  certificate a run is certified with exactly primes_needed primes and not one fewer, on Le's window with the
              linear-exponent bound (pipeline_sound_sharp, what --certify uses), with the crude bound
              (pipeline_sound_q_le) or on the crude window with the crude bound (pipeline_sound_q_crude), and never on
              the crude window with the linear bound (no theorem), on --qdeg's, the symmetric one or a widened one,
              for a link word, with a filter below 3n+1, with a repeated prime, without the all-points check or off
              the pinned engine (a plat route is judged by the plat theorem, pipeline_sound_sharpP); a corrupted
              residue, a corrupted lift and a wrong crt_lift are all caught; a --certify colour of 8_5 equals the
              stored one, on Le's window with the linear bound and on the crude window with the crude bound
  main        the command line: the unwidened fallback is labelled 'sym'; in scope (a 3-strand knot word, a plat knot
              with the plat parity) a failed interpolation on Le's (proved) window raises; out of scope it still falls
              back
  crt-lean    crt_lift against Lean's crtPair followed by symLift on the fixed inputs of Recon/Check.lean (run with
              `lean` directly, as aj/test_qhsolve.py does; needs the library built; --skip-lean skips it)
  window-lean the mirrors is_knot_word3, state_circles, le_window_a / le_window_q, crude_window_q, lean_generic_K and
              lean_coeff_bound against IsKnotWord, sA / sB, leLoA / leHiA / qLo / qHi, jonesRadius, EngineGeneric's
              order 3n+1, Nat.log2 (2 * jonesCoeffBound) and Nat.log2 (2 * jonesCoeffBoundLin) on the fixed words x
              colours of Recon/CheckSharp.lean
              (the stored 8_5, 8_10, 8_20, 4_1, 3_1, T(3,4), a link word, a word with s s^-1, n up to 69)
  certify-lean the per-run Lean check of --certify (lean_check_run): the genuine cases prove, a wrong window, a
              composite prime, too few primes for 2B (linear bound) and a link word fail (only their colour), and so
              does a missing certification theorem; --certify on an --out file recomputes its uncertified colours,
              certified (pipeline_sound_sharp) and Lean-checked, and a failing Lean check leaves the colour
              uncertified

    sage -python skein/test_sharp.py [--skip-lean]
"""
import sys, os, json, glob, random, subprocess, ast
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'skein'))
import modjones as mj
from import_cache import parse

fails = []
def check(name, ok, detail=''):
    print('  %-52s %s%s' % (name, 'ok' if ok else 'FAILED', (' ' + detail) if detail else ''), flush=True)
    if not ok: fails.append(name)

W85 = [-1, 2, 2, 2, -1, 2, 2, 2]; W810 = [-1, -1, -1, 2, -1, -1, 2, 2]; W41 = [1, -2, 1, -2]


def stored_runs():
    for f in sorted(glob.glob(os.path.join(ROOT, 'out', '*_cjones*.json')) + glob.glob(os.path.join(ROOT, 'out', 'ladder', '*_cjones*.json'))):
        try: d = json.load(open(f))
        except Exception: continue
        if d.get('word') is None or d.get('route') not in ('markov', 'plat', 'plat2b'): continue
        yield os.path.relpath(f, ROOT), d


def test_window():
    """T2: stored colours against Le's centred window."""
    n_in = ok_in = 0; ends = {}; heur = {}; heur_bad = []
    for f, d in stored_runs():
        w, m, route = d['word'], d['strands'], d['route']
        pres = d.get('plat'); cups, caps = (pres or {}).get('bottom'), (pres or {}).get('top')
        wr = mj.closure_writhe(w, route, pres)
        scope = route == 'markov' and m == 3 and mj.is_knot_word3(w)
        for Ns, v in d['values'].items():
            P = parse(v['J_normalised_q']); n = int(Ns) - 1
            lo, hi = mj.le_window_q(*mj.le_window_a(w, m, route, n, wr, cups, caps))
            inside = lo <= min(P) and max(P) <= hi
            if scope:
                n_in += 1; ok_in += inside
                e = ends.setdefault(tuple(w), [0, 0, 0]); e[0] += 1; e[1] += min(P) == lo; e[2] += max(P) == hi
            else:
                h = heur.setdefault(route if route != 'markov' else 'markov m=%d' % m, [0, 0]); h[0] += 1; h[1] += inside
                if not inside: heur_bad.append((f, int(Ns), (min(P), max(P)), (lo, hi)))
    check('in-scope stored colours inside the window', n_in > 0 and ok_in == n_in, '%d/%d' % (ok_in, n_in))
    for name, w in (('8_5', W85), ('8_10', W810)):
        e = ends.get(tuple(w), [0, 0, 0])
        check('both ends attained at every colour of %s' % name, e[0] > 0 and e[1] == e[0] and e[2] == e[0],
              'low %d/%d, high %d/%d' % (e[1], e[0], e[2], e[0]))
    for name, (tot, ok) in sorted(heur.items()):
        check('heuristic: stored %s colours inside the window' % name, ok == tot, '%d/%d' % (ok, tot))
    if heur_bad: print('    outside:', heur_bad[:5])
    # the window in q is the A-window rounded inwards (Lean's qLo = -(leHiA / 4), qHi = (-leLoA) / 4, floor division)
    for loA, hiA, want in ((-7, 5, (-1, 1)), (-8, 8, (-2, 2)), (3, 9, (-2, -1)), (-9, -3, (1, 2))):
        if mj.le_window_q(loA, hiA) != want: check('le_window_q rounding %s' % ((loA, hiA),), False)
    check('le_window_q rounds inwards (floor / ceil by 4)', True)
    # the crude window mirrors jonesRadius
    R = lambda w, n: (n * n + 2 * n) * abs(sum(1 if l > 0 else -1 for l in w)) + 3 * len(w) * n * n + 8 * n
    check('crude_window_q = [-(R/4), R/4], R = jonesRadius', all(mj.crude_window_q(w, n) == (-(R(w, n) // 4), R(w, n) // 4)
                                                             for w in (W85, W810, W41) for n in range(12)))


def points_kloop(pi, N, count, seed, K):
    """The plain filter: q^k != 1 for every k <= K (reference for the divisor test)."""
    rng = random.Random(seed * 1000003 + pi)
    pts = []; qs = set()
    while len(pts) < count:
        a = rng.randrange(2, pi - 1)
        q = pow(a, pi - 1 - 4, pi)
        if q in qs or pow(a, 4, pi) == 1: continue
        if any(pow(q, k, pi) == 1 for k in range(1, K + 1)): continue
        qs.add(q); pts.append(a)
    return pts


def test_filter():
    """T3: the point filter."""
    bad = []
    for p in mj.PRIMES[:3] + [65537, 7681]:
        for N in (1, 5, 20):
            if mj.points_for_prime(p, N, 300, 1) != points_kloop(p, N, 300, 1, mj.generic_K(N)): bad.append((p, N))
    check('divisor test == loop over k (same points, same order)', not bad, str(bad) if bad else '15 cases')
    # raising K from 3N+3 to max(3N+3, 4n+2) changes no point at the engine's primes (for these streams)
    bad = [(p, N) for p in mj.PRIMES[:2] for N in (10, 30) if mj.points_for_prime(p, N, 2000, 1) != points_kloop(p, N, 2000, 1, 3 * N + 3)]
    check('filter order max(3N+3, 4n+2) keeps the 3N+3 stream', not bad, str(bad) if bad else '')
    p = 7681
    def qint(a, k): return (pow(a, 2 * k, p) - pow(a, -2 * k, p)) * pow(pow(a, 2, p) - pow(a, -2, p), -1, p) % p
    ok_gen = ok_dist = True; tot = 0
    for N in (1, 3, 6, 10):
        n = N - 1; pts = mj.points_for_prime(p, N, 200, 3); tot += len(pts)
        ok_gen &= all(pow(a, 4, p) != 1 and all(qint(a, k) for k in range(1, mj.lean_generic_K(n) + 1)) for a in pts)
        ok_gen &= all(qint(a, k) for a in pts for k in range(1, mj.generic_K(N) + 1))
        ok_dist &= len({pow(a, -4, p) for a in pts}) == len(pts)
    check('p=7681: accepted points are EngineGeneric (3n+1) and K', ok_gen, '%d points' % tot)
    check('p=7681: accepted q = a^-4 are distinct', ok_dist)
    check('generic_K(N) >= 3n+1 and >= 4n+2', all(mj.generic_K(N) >= max(mj.lean_generic_K(N - 1), 4 * (N - 1) + 2) for N in range(1, 200)))


def test_certificate():
    """T4: the certificate and its runtime checks."""
    w = W85; n = 4; K = mj.generic_K(n + 1); PR = mj.cert_primes(60)
    B = mj.lean_coeff_bound(w, n, 'lin'); t = mj.primes_needed(B, PR)
    Bc = mj.lean_coeff_bound(w, n, 'crude'); tc = mj.primes_needed(Bc, PR)
    cert = lambda **kw: mj.certificate(**dict(dict(word=w, m=3, route='markov', n=n, window_kind='le', generic_K=K,
                                                   primes_used=PR[:t], hval=True, engine_ok=True), **kw))[0]
    check('--certify: Le window, linear bound, pipeline_sound_sharp', mj.CERT_KIND == 'le' and mj.CERT_BOUND_LEVEL == 'lin'
          and mj.CERT_THEOREMS == {('le', 'lin'): 'pipeline_sound_sharp', ('le', 'crude'): 'pipeline_sound_q_le',
                                   ('crude', 'crude'): 'pipeline_sound_q_crude'}
          and mj.cert_level('le') == 'lin' and mj.cert_level('crude') == 'crude' and mj.cert_theorem('le') == 'pipeline_sound_sharp'
          and mj.cert_theorem('crude') == 'pipeline_sound_q_crude' and mj.cert_theorem('sym') is None and mj.LE_FAILURE_RAISES)
    check('lean_coeff_bound lin = (n+1)^2 3^(n|w|)', all(mj.lean_coeff_bound(x, k, 'lin') == (k + 1) ** 2 * 3 ** (k * len(x))
                                                        for x in (W85, W41, []) for k in range(30)))
    check('certify_window = le_window_q(le_window_a) on the markov closure',
          all(mj.certify_window(x, k) == mj.le_window_q(*mj.le_window_a(x, 3, 'markov', k, mj.closure_writhe(x, 'markov')))
              and mj.certify_window(x, k, 'crude') == mj.crude_window_q(x, k) for x in (W85, W810, W41) for k in range(8)))
    check('certified with primes_needed primes (linear bound)', cert(), 't = %d (crude bound: %d)' % (t, tc))
    check('certified on Le window with the crude bound (pipeline_sound_q_le)', cert(level='crude', primes_used=PR[:tc])
          and not cert(level='crude'))
    check('certified on the crude window, crude bound (pipeline_sound_q_crude)', cert(window_kind='crude', primes_used=PR[:tc])
          and not cert(window_kind='crude'))
    check('not certified: crude window with the linear bound', not cert(window_kind='crude', level='lin', primes_used=PR[:tc]))
    check('not certified one prime short', not cert(primes_used=PR[:t - 1]))
    for kind in ('qdeg', 'sym', 'widened'):
        check('not certified on the %s window' % kind, not cert(window_kind=kind))
    check('not certified: link word [1, 1, 2]', not cert(word=[1, 1, 2]))
    # on the plat route the run is judged by the plat theorems (CERT_THEOREMS_P): the 4-plat of this word is a plat knot
    # with the plat parity, whose sharp bound (n+1) 3^(n|w|) (pipeline_sound_sharpP) the 3-strand primes cover, while
    # its crude bound (pipeline_sound_q_leP) needs more primes
    check('plat route: judged by the plat theorem (pipeline_sound_sharpP), not the crude one with these primes',
          cert(m=4, route='plat') and not cert(m=4, route='plat', level='crude'))
    check('not certified: 2-strand word', not cert(word=[1, 1, 1], m=2))
    check('not certified: filter order 3n < 3n+1', not cert(generic_K=3 * n))
    check('certified at filter order exactly 3n+1', cert(generic_K=3 * n + 1))
    check('not certified: repeated prime', not cert(primes_used=PR[:t] + PR[:1]))
    check('not certified: a composite modulus', not cert(primes_used=PR[:t - 1] + [PR[0] * 3]))
    check('not certified without the all-points check', not cert(hval=False))
    check('not certified off the pinned engine', not cert(engine_ok=False))
    check('cert_primes: distinct 31-bit primes, PRIMES first', PR[:len(mj.PRIMES)] == mj.PRIMES and len(set(PR)) == len(PR)
          and all(mj.is_prime32(p) and 2 ** 30 < p < 2 ** 31 for p in PR))
    from functools import reduce
    prod = lambda l: reduce(lambda x, y: x * y, l, 1)
    cp = mj.cert_primes_for(B)
    check('cert_primes_for(B): shortest prefix with prod > 2B', prod(cp) > 2 * B and prod(cp[:-1]) <= 2 * B, '%d primes' % len(cp))
    check('is_prime32 against trial division', all(mj.is_prime32(x) == (x > 1 and all(x % d for d in range(2, int(x ** 0.5) + 1)))
                                                  for x in list(range(0, 3000)) + [2147483647, 2147483649, 4294967291, 3215031751]))
    # hval, per prime: the interpolant is checked at every point; a corrupted residue fails the check
    N = 4; n4 = N - 1; lo, hi = mj.crude_window_q(W41, n4); p = mj.PRIMES[0]
    q_pts, vals = mj.residue_values(W41, 3, n4, 'markov', p, hi - lo + 1 + 8, 1, 4096, True, None)
    r = mj.interpolate_window(p, q_pts, vals, lo, hi, check_all=True)
    check('interpolant agrees with the engine at every point', r is not None and mj.residue_agrees(p, q_pts, vals, r))
    e0 = sorted(r)[len(r) // 2]
    check('a corrupted residue fails the all-points check', not mj.residue_agrees(p, q_pts, vals, {**r, e0: (r[e0] + 1) % p}))
    bad = list(vals); bad[3] = (bad[3] + 1) % p
    check('a corrupted engine value at a node fails check_all', mj.interpolate_window(p, q_pts, bad, lo, hi, check_all=True) is None)
    # the lift: every coefficient (zeros included) reduces to each residue, inside the window, |2Q| < M
    B4 = mj.lean_coeff_bound(W41, n4, 'crude'); ps = mj.cert_primes_for(B4)
    res = [mj.residue_for_prime((W41, 3, n4, 'markov', pi, lo, hi, 8, 1, 4096, True, None, True)) for pi in ps]
    Q = mj.crt_lift(res, ps)
    check('lift_reduces on the genuine lift', mj.lift_reduces(Q, res, ps, lo, hi), '%d primes' % len(ps))
    e1 = sorted(Q)[0]
    check('lift_reduces: a changed coefficient is caught', not mj.lift_reduces({**Q, e1: Q[e1] + 1}, res, ps, lo, hi))
    check('lift_reduces: a dropped coefficient is caught', not mj.lift_reduces({e: c for e, c in Q.items() if e != e1}, res, ps, lo, hi))
    check('lift_reduces: an exponent outside the window is caught', not mj.lift_reduces({**Q, hi + 1: 1}, res, ps, lo, hi))
    check('lift_reduces: |2Q| >= M is caught', not mj.lift_reduces({**Q, e1: Q[e1] + prod(ps)}, res, ps, lo, hi))
    real = mj.crt_lift
    try:
        mj.crt_lift = lambda rs, pr: {**real(rs, pr), lo: real(rs, pr).get(lo, 0) + 1}
        try: mj.coloured_jones_mod(W41, 3, n4, 'markov', ps, lo, hi, cert_bound=B4, check_all=True); raised = False
        except RuntimeError: raised = True
    finally: mj.crt_lift = real
    check('a wrong crt_lift makes the certified run raise', raised)
    check('cert_bound: too few primes -> None', mj.coloured_jones_mod(W41, 3, n4, 'markov', ps[:-1], lo, hi, cert_bound=B4, check_all=True) is None)
    # end to end: a certified colour of 8_5 equals the stored one, on Le's window (linear bound) and on the crude one
    stored = json.load(open(os.path.join(ROOT, 'out', 'ladder', '8_5_cjones.json')))['values']
    ok = True
    for kind in ('le', 'crude'):
        for N in (3, 5):
            n5 = N - 1; lo, hi = mj.certify_window(W85, n5, kind); B5 = mj.lean_coeff_bound(W85, n5, mj.cert_level(kind))
            ps = mj.cert_primes_for(B5)
            P, used = mj.coloured_jones_mod(W85, 3, n5, 'markov', ps, lo, hi, cert_bound=B5, check_all=True)
            ok &= mj.fmt(P) == stored[str(N)]['J_normalised_q'] and used == len(ps)
            ok &= mj.certificate(W85, 3, 'markov', n5, kind, mj.generic_K(N), ps[:used], hval=True, engine_ok=mj.engine_pinned())[0]
    check('certified 8_5 at N = 3, 5 (le + lin, crude + crude) = stored', ok)


def run_main(argv, patch=None):
    """modjones.py's command line in a subprocess (the interpreter running this test); `patch` is Python inserted
    just before the command-line block, to force a failure."""
    import subprocess
    path = os.path.join(ROOT, 'skein', 'modjones.py')
    if patch is None:
        return subprocess.run([sys.executable, path] + argv, capture_output=True, text=True, cwd=ROOT)
    code = ("import sys; sys.argv = %r; src = open(%r).read(); marker = \"if __name__ == '__main__':\"\n"
            "src = src.replace(marker, %r + '\\n' + marker, 1)\n"
            "exec(compile(src, %r, 'exec'), {'__name__': '__main__', '__file__': %r})") % (
            [path] + argv, path, patch, path, path)
    return subprocess.run([sys.executable, '-c', code], capture_output=True, text=True, cwd=ROOT)


def test_main():
    """P3 on the command line: the 'sym' label of the unwidened fallback, the raise on a failed Le window."""
    import tempfile, shutil
    tmp = tempfile.mkdtemp(prefix='test_sharp_')
    try:
        out = os.path.join(tmp, 'sym.json')
        r = run_main(['--braid', '1 1 1', '--strands', '2', '--qdeg', '0,0,0,0,0,0', '--nmin', '3', '--nmax', '3', '--out', out])
        e = json.load(open(out))['values']['3'] if r.returncode == 0 and os.path.exists(out) else {}
        check("the unwidened symmetric fallback is labelled 'sym'", e.get('window_kind') == 'sym' and 'widen_factor' not in e
              and not e.get('certified'), str({k: e.get(k) for k in ('window_kind', 'window', 'widen_factor')}) if e else r.stderr[-300:])
        r = run_main(['--braid', '1 -2 1 -2', '--strands', '3', '--nmin', '3', '--nmax', '3'],
                     patch='le_window_q = lambda loA, hiA: (0, 0)')
        check("in scope, a failed interpolation on Le's window raises", r.returncode != 0 and 'RuntimeError' in r.stderr
              and 'jonesQ_supportedIn_le' in r.stderr and 'retrying' not in r.stdout)
        r = run_main(['--bridge', '4_1', '--nmin', '3', '--nmax', '3'], patch='le_window_q = lambda loA, hiA: (0, 0)')
        ok = r.returncode != 0 and 'RuntimeError' in r.stderr and 'jonesQP_supportedIn_le' in r.stderr
        check("a plat knot is in scope too (Recon/Le/WindowP.lean): it raises", ok, '' if ok else r.stdout[-200:])
        r = run_main(['--bridge', '4_1', '--nmin', '3', '--nmax', '3'],
                     patch='le_window_q = lambda loA, hiA: (0, 0)\nplat_scope = lambda *a: False')
        ok = r.returncode == 0 and "window sym" in r.stdout
        check('out of scope (a plat outside plat_scope) it still falls back', ok, '' if ok else r.stdout[-200:])
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def test_certify_lean():
    """The per-run Lean check (lean_check_run) and --certify end to end: a wrong window, a composite prime and a
    failing check are caught; an uncertified stored colour is recomputed, certified on pipeline_sound_sharp."""
    if mj.lean_toolchain() is None:
        check('per-run Lean check: toolchain and built library present', False, 'lean_toolchain() is None'); return
    ps = lambda n: mj.cert_primes_for(mj.lean_coeff_bound(W41, n, 'lin'))
    good = {n: ('le',) + mj.certify_window(W41, n) + (ps(n),) for n in (1, 2, 3, 9)}
    check('lean_check_run: the genuine cases all prove', mj.lean_check_run(W41, good) == {1: True, 2: True, 3: True, 9: True})
    src = mj.lean_check_source(W41, good)[0]
    check('lean_check_source: jonesCoeffBoundLin, pipeline_sound_sharp, SharpSound',
          'import JonesRec.Recon.SharpSound' in src and '2 * jonesCoeffBoundLin' in src and '@pipeline_sound_sharp' in src
          and '2 * jonesCoeffBound ' not in src)
    lo, hi = mj.certify_window(W41, 2)
    bad = {**good, 2: ('le', lo, hi + 1, ps(2)), 3: ('le', lo, hi) + (ps(3)[:-1] + [2147483649],)}
    check('lean_check_run: a wrong window / a composite prime fail only their colour',
          mj.lean_check_run(W41, bad) == {1: True, 2: False, 3: False, 9: True})
    check('lean_check_run: too few primes for 2B fail', mj.lean_check_run(W41, {9: ('le',) + mj.certify_window(W41, 9)
                                                                               + (ps(9)[:-1],)}) == {9: False})
    saved = dict(mj.CERT_THEOREMS)
    try:
        mj.CERT_THEOREMS[('le', 'lin')] = 'pipeline_sound_missing'
        check('lean_check_run: a missing certification theorem fails', mj.lean_check_run(W41, {2: good[2]}) == {2: False})
    finally:
        mj.CERT_THEOREMS.clear(); mj.CERT_THEOREMS.update(saved)
    check('lean_check_run: a link word fails', mj.lean_check_run([1, 1, 2], {1: ('le',) + mj.certify_window([1, 1, 2], 1)
                                                                             + (ps(1),)}) == {1: False})
    psc = mj.cert_primes_for(mj.lean_coeff_bound(W41, 5, 'crude'))
    check('lean_check_run: the crude window (crude bound)', mj.lean_check_run(W41, {5: ('crude',) + mj.certify_window(W41, 5, 'crude')
                                                                                    + (psc,)}) == {5: True}
          and mj.lean_check_run(W41, {5: ('crude',) + mj.certify_window(W41, 5, 'crude') + (psc[:-1],)}) == {5: False})
    import tempfile, shutil
    tmp = tempfile.mkdtemp(prefix='test_sharp_')
    try:
        out = os.path.join(tmp, '4_1.json')
        r = run_main(['--braid', '1 -2 1 -2', '--strands', '3', '--nmax', '3', '--out', out])
        d0 = json.load(open(out))['values']
        check('default run: Le window, uncertified', r.returncode == 0 and all(v['window_kind'] == 'le' and not v['certified']
                                                                          for v in d0.values()), r.stderr[-300:])
        r = run_main(['--braid', '1 -2 1 -2', '--strands', '3', '--nmax', '4', '--certify', '--out', out])
        d = json.load(open(out))['values']
        ok = r.returncode == 0 and all(d[str(N)].get('certified') and d[str(N)].get('lean_checked') is True
                                       and d[str(N)]['cert_theorem'] == 'pipeline_sound_sharp'
                                       and d[str(N)]['bound_bits'] == (2 * mj.lean_coeff_bound(W41, N - 1, 'lin')).bit_length()
                                       and d[str(N)]['window'] == list(mj.certify_window(W41, N - 1)) for N in range(1, 5))
        ok = ok and 'recomputing' in r.stdout and all(d[s]['agrees_with_stored'] and d[s]['J_normalised_q'] == d0[s]['J_normalised_q']
                                                       for s in d0)
        check('--certify recomputes the uncertified colours, Lean-checked', ok, '' if ok else r.stdout[-300:] + r.stderr[-300:])
        r = run_main(['--braid', '1 -2 1 -2', '--strands', '3', '--nmax', '4', '--certify', '--out', out])
        ok = r.returncode == 0 and 'Lean check' not in r.stdout and 'N=' not in r.stdout
        check('--certify skips certified colours', ok, '' if ok else r.stdout[-200:])
        out2 = os.path.join(tmp, 'bad.json')
        r = run_main(['--braid', '1 -2 1 -2', '--strands', '3', '--nmin', '2', '--nmax', '2', '--certify', '--out', out2],
                     patch='_lcs = lean_check_source\n'
                           'lean_check_source = lambda w, c, level=None: _lcs(w, {n: (k, lo, hi + 1, p) for n, (k, lo, hi, p) in c.items()}, level)')
        e = json.load(open(out2))['values']['2'] if os.path.exists(out2) else {}
        ok = r.returncode == 0 and e.get('lean_checked') is False and e.get('certified') is False and 'FAILED at N = [2]' in r.stdout
        check('a failing Lean check makes the colour uncertified', ok, '' if ok else r.stdout[-300:])
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def lean_records(path):
    """{label: data} from the `#eval ("label", ...)` lines of a Lean file, run with `lean` and LEAN_PATH (no lake)."""
    ldir = os.path.join(ROOT, 'lean')
    tc = open(os.path.join(ldir, 'lean-toolchain')).read().strip().replace('/', '--').replace(':', '---')
    lean = os.path.expanduser('~/.elan/toolchains/%s/bin/lean' % tc)
    paths = [os.path.join(ldir, '.lake', 'build', 'lib', 'lean')]
    pk = os.path.join(ldir, '.lake', 'packages')
    for d in sorted(os.listdir(pk)) if os.path.isdir(pk) else []:
        paths.append(os.path.join(pk, d, '.lake', 'build', 'lib', 'lean'))
    r = subprocess.run([lean, path], cwd=ldir, capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=':'.join(paths)))
    recs = []
    for line in r.stdout.splitlines():
        if line.startswith('("'): recs.append(line.strip())
        elif recs and line.startswith(' ') and line.strip(): recs[-1] += ' ' + line.strip()
    out = {}
    for rec in recs:
        t = ast.literal_eval(rec.replace('true', 'True').replace('false', 'False'))
        out[t[0]] = t[1] if len(t) == 2 else tuple(t[1:])     # Lean prints ("a", (b, c)) as ("a", b, c)
    return r, out


def test_crt_lean():
    """T6: crt_lift = symLift (crtPair rs ps).1 (prod ps) on Recon/Check.lean's crtCases."""
    r, L = lean_records('JonesRec/Recon/Check.lean')
    if r.returncode != 0 or 'crtPair' not in L:
        check('crt_lift vs Lean crtPair + symLift', False, 'the Lean file did not run: %s' % (r.stdout[-300:] + r.stderr[-300:]))
        return
    from functools import reduce
    symLift = lambda x, M: x - M if x > M // 2 else x
    mism = []
    for rs, ps, out, Mtot in L['crtPair']:
        py = mj.crt_lift([{0: x} if x else {} for x in rs], ps).get(0, 0)
        if Mtot != reduce(lambda x, y: x * y, ps) or py != symLift(out, Mtot): mism.append((rs, ps, symLift(out, Mtot), py))
    check('crt_lift vs Lean crtPair + symLift', not mism, '%d inputs agree%s' % (len(L['crtPair']), '; differ: %s' % mism[:3] if mism else ''))


def test_window_lean():
    """T1: the Python mirrors against the Lean definitions on the fixed words and colours of Recon/CheckSharp.lean."""
    r, L = lean_records('JonesRec/Recon/CheckSharp.lean')
    if r.returncode != 0 or '8_5' not in L:
        check('mirrors vs Lean (CheckSharp.lean)', False, 'the Lean file did not run: %s' % (r.stdout[-300:] + r.stderr[-300:]))
        return
    names = ('8_5', '8_10', '8_20', '4_1', '3_1', 's1s2s1s2', 'T(3,4)', 'link', 'cancel', 'empty')
    check('CheckSharp.lean printed every record', all(k in L for k in names), '%d records' % len(L))
    stored = {os.path.basename(f).split('_cjones')[0]: d['word'] for f, d in stored_runs() if d['route'] == 'markov'}
    check('CheckSharp words are the stored 8_5, 8_10, 8_20', all(k in stored and L[k][0] == stored[k] for k in ('8_5', '8_10', '8_20'))
          and L['8_5'][0] == W85 and L['8_10'][0] == W810 and L['4_1'][0] == W41)
    mism = {k: [] for k in ('knot', 'sA', 'sB', 'writhe', 'leLoA', 'leHiA', 'qLo', 'qHi', 'jonesRadius', 'generic', 'log2',
                            'log2 lin')}
    cases = 0
    for name in names:
        if name not in L: continue
        w, knot, sA, sB, wr, rows = L[name]
        py_wr = mj.closure_writhe(w, 'markov')
        for key, lv, pv in (('knot', knot, mj.is_knot_word3(w)), ('sA', sA, mj.state_circles(w, 3, 'markov', True)),
                            ('sB', sB, mj.state_circles(w, 3, 'markov', False)), ('writhe', wr, py_wr)):
            if lv != pv: mism[key].append((name, lv, pv))
        for n, loA, hiA, qLo, qHi, R, R4, gen, lg, lgl in rows:
            cases += 1
            ploA, phiA = mj.le_window_a(w, 3, 'markov', n, py_wr)
            pq = mj.le_window_q(ploA, phiA)
            for key, lv, pv in (('leLoA', loA, ploA), ('leHiA', hiA, phiA), ('qLo', qLo, pq[0]), ('qHi', qHi, pq[1]),
                                ('jonesRadius', (-R4, R4), mj.crude_window_q(w, n)), ('generic', gen, mj.lean_generic_K(n)),
                                ('log2', lg, (2 * mj.lean_coeff_bound(w, n, 'crude')).bit_length() - 1),
                                ('log2 lin', lgl, (2 * mj.lean_coeff_bound(w, n, 'lin')).bit_length() - 1)):
                if lv != pv: mism[key].append((name, n, lv, pv))
            if R4 != R // 4: mism['jonesRadius'].append((name, n, 'R/4', R, R4))
    for key, bad in mism.items():
        unit = '%d words' % len(names) if key in ('knot', 'sA', 'sB', 'writhe') else '%d (word, n) cases' % cases
        check('Lean vs Python: %s' % key, not bad, unit if not bad else str(bad[:3]))
    signs = [(q[3], q[4]) for name in names if name in L for q in L[name][5]]
    check('the fixed cases include qLo < 0, qLo > 0 and ends off multiples of 4',
          any(a < 0 for a, _ in signs) and any(a > 0 for a, _ in signs)
          and any(q[1] % 4 or q[2] % 4 for name in names if name in L for q in L[name][5]))


def test_guards():
    """The guards that keep --certify honest: no Lean toolchain, or a library that does not rebuild, leaves colours
    uncertified; an --out file of another presentation is refused and left unchanged; a file recording no word is
    recomputed under --certify, not trusted."""
    import tempfile, shutil
    tmp = tempfile.mkdtemp(prefix='test_sharp_')
    try:
        args = ['--braid', '1 -2 1 -2', '--strands', '3', '--nmin', '2', '--nmax', '2', '--certify']
        for name, patch in (('no Lean toolchain', 'lean_toolchain = lambda: None'),
                            ('a library that does not rebuild', 'lean_library_fresh = lambda lean, ldir, timeout=7200: False')):
            out = os.path.join(tmp, 'guard.json')
            if os.path.exists(out): os.remove(out)
            r = run_main(args + ['--out', out], patch=patch)
            e = json.load(open(out))['values']['2'] if os.path.exists(out) else {}
            ok = r.returncode == 0 and e.get('certified') is False and not e.get('lean_checked')
            check('--certify with %s: uncertified' % name, ok, '' if ok else r.stdout[-200:] + r.stderr[-200:])
        other = os.path.join(tmp, 'other.json')
        r = run_main(['--braid', '1 1 1 2', '--strands', '3', '--nmax', '2', '--out', other])
        before = open(other, 'rb').read() if r.returncode == 0 and os.path.exists(other) else None
        r = run_main(['--braid', '1 -2 1 -2', '--strands', '3', '--nmax', '3', '--out', other])
        ok = before is not None and r.returncode == 2 and open(other, 'rb').read() == before
        check('an --out file of another word is refused and left unchanged', ok, r.stderr[-200:])
        if mj.lean_toolchain() is not None:
            bare = os.path.join(tmp, 'bare.json')
            json.dump({'values': {'2': {'J_normalised_q': '1', 'certified': False}}}, open(bare, 'w'))
            r = run_main(args + ['--out', bare])
            d = json.load(open(bare))
            e = d['values']['2']
            ok = (r.returncode == 0 and e.get('certified') is True and e.get('lean_checked') is True
                  and e['J_normalised_q'] != '1' and d.get('word') == [1, -2, 1, -2])
            check('a file recording no word is recomputed under --certify', ok, '' if ok else r.stdout[-300:])
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == '__main__':
    print('window:'); test_window()
    print('filter:'); test_filter()
    print('certificate:'); test_certificate()
    print('main:'); test_main()
    print('guards:'); test_guards()
    if '--skip-lean' not in sys.argv:
        print('crt-lean:'); test_crt_lean()
        print('window-lean:'); test_window_lean()
        print('certify-lean:'); test_certify_lean()
    print('\n%s' % ('all sharp checks pass' if not fails else 'FAILED: ' + ', '.join(fails)))
    sys.exit(1 if fails else 0)
