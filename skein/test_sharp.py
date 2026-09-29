"""The layer of skein/modjones.py that ties a run to the Lean theorems of lean/JonesRec/Recon: Le's centred window,
the point filter, the run certificate and its runtime checks, and the CRT lift.

  window      every stored colour of a 3-strand knot word (route markov, the Lean scope) lies in Le's centred
              q-window, and for the alternating 8_5 and 8_10 both ends are attained at every colour; the same
              formula on the closure actually evaluated contains every stored plat, 2b-plat and 2-strand colour
              (a heuristic there: Lean says nothing about those routes)
  filter      the divisor test accepts exactly the points of the plain loop over k, the accepted points satisfy
              EngineGeneric ([k] != 0 for k <= 3n+1, computed directly) and a^4 != 1, and their q are distinct --
              at p = 7681, where p - 1 has many small divisors, as well as at the engine's primes
  certificate a run is certified with exactly primes_needed primes and not one fewer, and never on an unproved
              window (Le's, --qdeg, the symmetric one, a widened one), for a link word, on a plat, with a filter
              below 3n+1, with a repeated prime, without the all-points check or off the pinned engine; a corrupted
              residue, a corrupted lift and a wrong crt_lift are all caught; a --certify colour of 8_5 equals the
              stored one
  crt-lean    crt_lift against Lean's crtPair followed by symLift on the fixed inputs of Recon/Check.lean (run with
              `lean` directly, as aj/test_qhsolve.py does; needs the library built; --skip-lean skips it)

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
    B = mj.lean_coeff_bound(w, n, 'crude'); t = mj.primes_needed(B, PR)
    cert = lambda **kw: mj.certificate(**dict(dict(word=w, m=3, route='markov', n=n, window_kind='crude', generic_K=K,
                                                   primes_used=PR[:t], hval=True, engine_ok=True), **kw))[0]
    check('certified with primes_needed primes', cert(), 't = %d' % t)
    check('not certified one prime short', not cert(primes_used=PR[:t - 1]))
    for kind in ('le', 'qdeg', 'sym', 'widened'):
        check('not certified on the %s window' % kind, not cert(window_kind=kind))
    check('not certified: link word [1, 1, 2]', not cert(word=[1, 1, 2]))
    check('not certified: plat route', not cert(m=4, route='plat'))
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
    # end to end: a certified colour of 8_5 equals the stored one
    stored = json.load(open(os.path.join(ROOT, 'out', 'ladder', '8_5_cjones.json')))['values']
    ok = True
    for N in (3, 5):
        n5 = N - 1; lo, hi = mj.crude_window_q(W85, n5); B5 = mj.lean_coeff_bound(W85, n5, 'crude'); ps = mj.cert_primes_for(B5)
        P, used = mj.coloured_jones_mod(W85, 3, n5, 'markov', ps, lo, hi, cert_bound=B5, check_all=True)
        ok &= mj.fmt(P) == stored[str(N)]['J_normalised_q'] and used == len(ps)
        ok &= mj.certificate(W85, 3, 'markov', n5, 'crude', mj.generic_K(N), ps[:used], hval=True, engine_ok=mj.engine_pinned())[0]
    check('certified 8_5 at N = 3, 5 equals the stored colours', ok)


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
        out[t[0]] = t[1]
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


if __name__ == '__main__':
    print('window:'); test_window()
    print('filter:'); test_filter()
    print('certificate:'); test_certificate()
    if '--skip-lean' not in sys.argv:
        print('crt-lean:'); test_crt_lean()
    print('\n%s' % ('all sharp checks pass' if not fails else 'FAILED: ' + ', '.join(fails)))
    sys.exit(1 if fails else 0)
