"""The Python engine against its Lean executable specification, number for number.

lean/JonesRec/Engine/Algorithm.lean writes the whole per-colour computation -- quantum integers, theta nets,
tetrahedra, recoupling coefficients, twists, the 6j tables (direct and by the row recurrence), the braid generators,
the Markov closure and the normalisation to J(N)/[N] -- as Lean functions, and its optimisations are theorems there.
This test runs that file over GF(65537) at the point A = 2376 and checks that skein/modjones.py produces the same
numbers at the same point.  It then runs the path a --certify run takes -- residue_values at the first two 31-bit
certification primes, on the batches of points --certify draws (so matmul_mod's Karatsuba branch and inv_vec's batched
branch) -- for 4_1 and 8_5 at n = 0..4, and checks points spread through each batch against Lean's jonesEval, written
to a temporary Lean file.  Then the general plat engine: lean/JonesRec/Engine/Plat/Algorithm.lean writes
plat_closure_general (any 2b-plat, any non-crossing cups and caps) as EngineP.closure / EngineP.jones; the records
lean/JonesRec/Engine/Plat/Check.lean prints are checked against the dense and both sparse plat engines, the plat data
functions and the point filter, and a temporary Lean file evaluates EngineP.jones on 4_1 (4-plat), 8_5 (nested
6-plat), 9_42 (6-plat) and 6_1 (nested 8-plat) at points --certify would draw and at points where q has order exactly
platGenOrder - 1, platGenOrder and platGenOrder + 1.  Last the m-strand certified path: residue_values as --certify
runs it on m != 3 strands (the nested 2m-plat on the sparse plat engine, direct 6j families) at the first two
certification primes, for knot words on m = 2, 3 (nested), 4, 5 and 6 strands, against Lean's EngineP.jones on
Plat.ofBraid m w, again in a temporary Lean file.  A Lean value is what the mathematics says; a Python value is what
the engine computes; the test is the bridge between "the algorithm is verified" and "this code implements it".

    sage -python skein/test_lean_engine.py
"""
import sys, os, subprocess, ast
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'skein')); sys.path.insert(0, os.path.join(ROOT, 'aj'))
import numpy as np, modjones as mj

P, A = 65537, 2376            # Check.lean: the first Kauffman point the engine draws for P
ok_all = True
def report(name, ok, detail=''):
    global ok_all; ok_all &= bool(ok)
    print("  %-46s %s%s" % (name, 'ok' if ok else 'FAILED', (' ' + detail) if detail else ''), flush=True)


def lean_values(path='JonesRec/Engine/Check.lean'):
    """{label: data} from every `#eval ("label", ...)` line the Lean file `path` (relative to lean/, or absolute) prints.

    `lean` is invoked directly, with LEAN_PATH built from the workspace, rather than through `lake env`: lake takes
    a workspace lock even for `env`, and a second lake process -- or a stale one -- makes it hang without spawning
    lean at all.  The path is what `lake env` would set: this library's build and every package's."""
    ldir = os.path.join(ROOT, 'lean')
    tc = open(os.path.join(ldir, 'lean-toolchain')).read().strip().replace('/', '--').replace(':', '---')
    lean = os.path.expanduser('~/.elan/toolchains/%s/bin/lean' % tc)
    paths = [os.path.join(ldir, '.lake', 'build', 'lib', 'lean')]
    pk = os.path.join(ldir, '.lake', 'packages')
    for d in sorted(os.listdir(pk)) if os.path.isdir(pk) else []:
        paths.append(os.path.join(pk, d, '.lake', 'build', 'lib', 'lean'))
    r = subprocess.run([lean, path], cwd=ldir, capture_output=True, text=True,
                       env=dict(os.environ, LEAN_PATH=':'.join(paths)))
    out = {}; recs = []
    for line in r.stdout.splitlines():
        if line.startswith('("'): recs.append(line.strip())            # a new #eval record
        elif recs and line.startswith(' ') and line.strip(): recs[-1] += ' ' + line.strip()   # a wrapped one
    for rec in recs:
        t = ast.literal_eval(rec.replace('true', 'True').replace('false', 'False'))
        out[t[0]] = t[1] if len(t) == 2 else tuple(t[1:])
    if r.returncode != 0 or not out:
        print(r.stdout[-2000:]); print(r.stderr[-2000:])
        raise SystemExit("%s did not compile or printed nothing" % path)
    return out


L = lean_values()
mp = mj.ModPoints(P, np.array([A], dtype=np.int64))
v = lambda x: int(np.asarray(x).reshape(-1)[0])
print("Python engine vs lean/JonesRec/Engine/Check.lean at p=%d, A=%d (%d Lean values)" % (P, A, len(L)))

report("[n], n = 1..6", L['qint 1..6'] == [v(mp.qint(n)) for n in range(1, 7)])
report("[n]!, n = 0..5", L['qfact 0..5'] == [v(mp.qfact(n)) for n in range(6)])
report("Delta_n, n = 0..5", L['Delta 0..5'] == [v(mp.Delta(n)) for n in range(6)])
report("theta on 8 triples", all(v(mp.theta(*t)) == val for t, val in L['theta']))
tets = [(2,2,2,2,2,2), (2,2,0,2,2,2), (4,2,2,2,2,4), (3,3,2,3,3,4), (2,4,2,2,2,4), (3,5,2,3,3,4)]
report("Tet on 6 label sets", L['tet'] == [v(mp.tet(*t)) for t in tets])
recs = [(2,2,2,2,2,2), (2,2,0,2,2,2), (2,2,2,2,2,0), (3,3,2,3,3,4), (2,2,4,2,4,2), (3,3,0,3,5,2)]
report("6j coefficients on 6 label sets", L['recouple'] == [v(mp.recouple(*t)) for t in recs])
tws = [(2,2,1), (2,2,-1), (2,0,1), (3,4,1), (3,2,-1), (1,0,1)]
report("twist eigenvalues, both signs", L['twist'] == [v(mp.twist(n, n, c, s)) for n, c, s in tws])

def table(n, j, fast):
    cs, es, U = (mj.sixj_rows_fast if fast else mj.sixj_rows)(mp, n, j)
    return cs, [[v(x) for x in row] for row in U[:, :, 0]]
for key, (n, j) in (('sixj direct n=2 j=2', (2, 2)), ('sixj rec    n=3 j=3', (3, 3)),
                    ('sixj rec    n=3 j=5', (3, 5)), ('sixj rec    n=4 j=4', (4, 4))):
    cs, U = table(n, j, fast='rec' in key); lcs, lU = L[key]
    report("6j table n=%d j=%d (%s)" % (n, j, 'row recurrence' if 'rec' in key else 'direct'),
           lcs == cs and lU == U, '%dx%d' % (len(U), len(U)))
report("6j table n=3 j=3: Lean recurrence == Lean direct", L['sixj rec    n=3 j=3'][1] == L['sixj direct n=3 j=3'])

for name, w in (('4_1', [1, -2, 1, -2]), ('8_5', [-1, 2, 2, 2, -1, 2, 2, 2]), ('3_1s', [1, 1, 1, 2])):
    J = mj.jones_at_points(w, 3, 'markov', P, np.array([A], dtype=np.int64), 5)
    report("J(N)/[N] N=1..5, word %s (%s)" % (w, name), L['J/[N] %s N=1..5' % name] == [v(x) for x in J[:, 0]])
cl = []
for n in range(4):
    m2 = mj.ModPoints(P, np.array([A], dtype=np.int64)); m2.qftab_L = 3 * n + 4; mj.qfact_tables(m2, m2.qftab_L)
    cl.append(v(mj.markov_closure_fast(m2, [1, -2, 1, -2], n)))
report("raw Markov closure n=0..3, 4_1", L['closure 4_1'] == cl)

# ---------------------------------------------------------------------------------------------------------------
# The certified path.  The checks above run at p = 65537 on one point, where matmul_mod takes its single-matmul branch
# and inv_vec its scalar one.  A --certify run works at 31-bit primes, where C (p-1)^2 >= 2^53 sends every matmul to
# the three-limb Karatsuba branch, and on batches of W + 8 points (W the width of certify_window, Le's centred window),
# where inv_vec takes its batched prefix-product branch.  So here residue_values -- the function residue_for_prime,
# hence --certify, calls for the engine's values, framing, sign and division by [N] included -- runs exactly as
# --certify runs it (certify_window, seed 1, chunk 4096) at the first two certification primes, and Lean's jonesEval (= Engine.jones, by
# jonesEval_eq) is evaluated at points spread through each batch.  The branches taken are counted, so the test
# fails if it stops exercising them.
import collections, tempfile, shutil
CERT_P = mj.cert_primes(2)
CERT_WORDS = (('4_1', [1, -2, 1, -2]), ('8_5', [-1, 2, 2, 2, -1, 2, 2, 2]))
CERT_NMAX = 4
hits = collections.Counter()
_inv_vec, _matmul_mod = mj.inv_vec, mj.matmul_mod
def counted_inv_vec(x, p):
    a = np.asarray(x)
    hits['inv_vec batched' if a.ndim >= 2 and a.shape[0] * a.shape[1] >= 256 and a.shape[0] >= 8 else 'inv_vec scalar'] += 1
    return _inv_vec(x, p)
def counted_matmul_mod(p, X, Y):
    hits['matmul single' if int(X.shape[-1]) * (int(p) - 1) ** 2 < (1 << 53) else 'matmul Karatsuba'] += 1
    return _matmul_mod(p, X, Y)
mj.inv_vec, mj.matmul_mod = counted_inv_vec, counted_matmul_mod
cases = []                               # (label, prime, word, n, [A points], [Python values])
try:
    for pc in CERT_P:
        for name, w in CERT_WORDS:
            for n in range(CERT_NMAX + 1):
                lo, hi = mj.certify_window(w, n); count = hi - lo + 1 + 8
                q_pts, vals = mj.residue_values(w, 3, n, 'markov', pc, count, 1, 4096, True, None)
                pts = mj.points_for_prime(pc, n + 1, count, 1)
                assert len(vals) == count and q_pts == [pow(a, pc - 5, pc) for a in pts]
                idx = sorted({0, 1, count // 2, count - 1})
                cases.append(('cert p=%d %s n=%d K=%d' % (pc, name, n, count), pc, w, n,
                              [pts[i] for i in idx], [vals[i] for i in idx]))
finally:
    mj.inv_vec, mj.matmul_mod = _inv_vec, _matmul_mod
report("certified path: 31-bit primes, Karatsuba matmul", hits['matmul Karatsuba'] > 0 and hits['matmul single'] == 0,
       '%d matmuls at p = %s' % (hits['matmul Karatsuba'], ', '.join(map(str, CERT_P))))
report("certified path: batched inv_vec exercised", hits['inv_vec batched'] > 0,
       '%d batched, %d scalar inversions' % (hits['inv_vec batched'], hits['inv_vec scalar']))
src = ['import JonesRec.Engine.Algorithm', 'import Mathlib.Tactic.NormNum.Prime', '', 'namespace JonesRec.Engine', '']
for i, pc in enumerate(CERT_P):
    src += ['abbrev PC%d : ℕ := %d' % (i, pc), 'instance : Fact (Nat.Prime PC%d) := ⟨by norm_num⟩' % i]
for label, pc, w, n, pts, _ in cases:
    src.append('#eval ("%s", (%s : List (ZMod PC%d)).map fun a => (jonesEval a %s %d).val)'
               % (label, str(pts), CERT_P.index(pc), str(w), n))
src += ['', 'end JonesRec.Engine', '']
tmp = tempfile.mkdtemp(prefix='jonesrec_cert_'); path = os.path.join(tmp, 'CertCheck.lean')
open(path, 'w').write('\n'.join(src))
try: LC = lean_values(path)
finally: shutil.rmtree(tmp, ignore_errors=True)
bad = [label for label, pc, w, n, pts, vals in cases if LC.get(label) != vals]
report("certified path: residue_values == Lean jonesEval", not bad,
       '%d batches, %d points%s' % (len(cases), sum(len(c[4]) for c in cases), ('; differs: ' + ', '.join(bad)) if bad else ''))

# ---------------------------------------------------------------------------------------------------------------
# The plat engine (plan T3).  lean/JonesRec/Engine/Plat/Algorithm.lean writes plat_closure_general -- the closure
# <caps| rho(word) |cups> of a 2b-plat with any non-crossing cups and caps, on the admissible comb label paths -- and its
# normalisation as EngineP.closure / EngineP.jones.  First the records Engine/Plat/Check.lean prints: its closures and
# J(N)/[N] at A = 2376 against the dense plat_closure_general and the sparse plat_closure_sparse (direct 6j families
# and row recurrence), its plat data against plat_traverse / plat_writhe_general / is_plat_knot, and its genericity
# order platGenOrder b n against the point filter generic_K.  Then, in a temporary Lean file, EngineP.jones at points
# the Python draws (points_for_prime, a 31-bit prime) and at points where q = a^-4 has order exactly
# platGenOrder - 1, platGenOrder and platGenOrder + 1: the Lean and the three Python engines must agree number for
# number at every point, and at the random points and at order platGenOrder + 1 (where [1], ..., [b n + 1] != 0,
# Lean's EngineGenericP) the value must be the stored J(N)/[N] at q.
def plat_J(mp, f, w, b, n, bot, top):
    """[closure, J(N)/[N]] per point: residue_values' normalisation with the plat writhe (plat_writhe_general)."""
    wr = mj.plat_writhe_general(w, bot, top, 2 * b)
    c = f(mp, w, b, n, [list(x) for x in bot], [list(x) for x in top])
    x = mp.mul(c, mp.apow(-wr * n * (n + 2)))
    if (n * (wr + 1)) % 2: x = mp.neg(x)
    x = mp.mul(x, mp.inv(mp.qint(n + 1)))
    return [int(y) for y in np.asarray(c).reshape(-1)], [int(y) for y in np.asarray(x).reshape(-1)]
PLAT_ENGINES = (('dense', mj.plat_closure_general),
                ('sparse direct', lambda *a: mj.plat_closure_sparse(*a, direct=True)),
                ('sparse recurrence', lambda *a: mj.plat_closure_sparse(*a, direct=False)))
def nested_pairs(b): return [(i, 2 * b + 1 - i) for i in range(1, b + 1)]
# (Check.lean tag, knot, b, word, cups, caps, colours n = 0..nn-1, stored run, stored chirality: +1 same, -1 mirror)
PLATS = (('4_1 4-plat', '4_1', 2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)], 5, 'skein/fixtures/4_1_cjones.json', 1),
         ('8_5 nested', '8_5', 3, [-1, 2, 2, 2, -1, 2, 2, 2], nested_pairs(3), nested_pairs(3), 4,
          'skein/fixtures/8_5_cjones.json', 1),
         ('9_42 6-plat', '9_42', 3, [1, -4, -3, 5, -3, -4, -4, 3, -2], [(1, 4), (2, 3), (5, 6)],
          [(1, 2), (3, 4), (5, 6)], 4, 'skein/fixtures/ladder_9_42_cjones.json', 1),
         ('6_1 nested', '6_1', 4, [1, 1, 2, -1, -3, 2, -3], nested_pairs(4), nested_pairs(4), 3,
          'skein/fixtures/6_1_cjones.json', -1))

LP = lean_values('JonesRec/Engine/Plat/Check.lean')
print("\nPython plat engines vs lean/JonesRec/Engine/Plat/Check.lean at p=%d, A=%d (%d Lean values)" % (P, A, len(LP)))
for tag, knot, b, w, bot, top, nn, _, _ in PLATS:
    lc, lJ = LP['EngineP closure %s n=0..%d' % (tag, nn - 1)], LP['EngineP J/[N] %s N=1..%d' % (tag, nn)]
    for ename, f in PLAT_ENGINES:
        cl, J = zip(*[plat_J(mj.ModPoints(P, np.array([A], dtype=np.int64)), f, w, b, n, bot, top) for n in range(nn)])
        report("%s: closure and J/[N], N<=%d (%s)" % (tag, nn, ename),
               lc == [c[0] for c in cl] and lJ == [x[0] for x in J])
for tag, key in (('4_1 4-plat', '4_1 3-braid N=1..5'), ('8_5 nested', '8_5 3-braid N=1..4')):
    report("EngineP %s == Lean 3-strand Engine" % tag, LP['Engine J/[N] ' + key] == LP['EngineP J/[N] %s N=%s' % (tag, key.split('N=')[1])])
CHECK_ORDER = [PLATS[i] for i in (0, 2, 1, 3)]     # Check.lean's order: 4_1, 9_42, 8_5, 6_1
report("plats are knots, plat writhes (4 closures)",
       list(LP['plats are knots']) == [mj.is_plat_knot(w, bot, top, 2 * b) for _, _, b, w, bot, top, _, _, _ in CHECK_ORDER]
       and list(LP['plat writhes']) == [mj.plat_writhe_general(w, bot, top, 2 * b)
                                        for _, _, b, w, bot, top, _, _, _ in CHECK_ORDER])
def py_plat_data(b, w, bot, top):
    L = 2 * b; comps, orient = mj.plat_traverse(w, bot, top, L)
    anti = sum(orient[(i, abs(l))] != orient[(i, abs(l) + 1)] for i, l in enumerate(w))
    return (comps, mj.plat_writhe_general(w, bot, top, L), anti, mj.plat_traverse([], bot, top, L)[0],
            mj.is_plat_knot(w, bot, top, L))
recs = LP['plat data (name, b, word, bottom, top, components, writhe, antiparallel, circles, knot)']
bad = [r[0] for r in recs if tuple(r[5:]) != py_plat_data(*r[1:5])]
report("plat data (components, writhe, antiparallel, circles, knot)", LP['plat data mismatches'] == [] and not bad,
       '%d plats%s' % (len(recs), ('; differs: ' + ', '.join(bad)) if bad else ''))
GO = LP['platGenOrder b=1..6 n=0..6']            # GO[b - 1][n]
report("platGenOrder = divisor walks (label triples, paths)",
       GO == LP['divisor walk over label triples b=1..6 n=0..6']
       and all(e == g == GO[b - 1][n] for b, n, e, g in
               LP['divisor walk over paths, nested and adjacent plans, all letters (b, n, exact, platGenOrder)']))
report("point filter generic_K(n+1, b) >= platGenOrder b n, b<=6, n<=6",
       all(mj.generic_K(n + 1, b) >= GO[b - 1][n] for b in range(1, 7) for n in range(7)))

def small_prime(x):
    return x > 1 and all(x % d for d in range(2, int(x ** 0.5) + 1))
def order_points(K, lo=40000):
    """(p, [a, a^u]): the least prime p >= lo with 4K | p - 1, a of multiplicative order 4K (so q = a^-4 has order
    exactly K: [k] = 0 iff K | k), u the least odd prime prime to K."""
    p = lo - lo % (4 * K) + 1
    while not small_prime(p): p += 4 * K
    rs = [r for r in range(2, 4 * K + 1) if (4 * K) % r == 0 and small_prime(r)]
    a = next(x for x in (pow(g, (p - 1) // (4 * K), p) for g in range(2, p)) if all(pow(x, 4 * K // r, p) != 1 for r in rs))
    u = next(r for r in (3, 5, 7, 11, 13) if K % r)
    return p, [a, pow(a, u, p)]
def stored_at(P_q, ch, p, a):
    q = pow(a, p - 5, p)
    return sum(c * pow(q, (ch * e) % (p - 1), p) for e, c in P_q.items()) % p
import json
def parse_q(s):
    out = {}
    for t in s.split(' + '):
        if '*q^' in t: c, e = t.split('*q^'); out[int(e)] = int(c)
        else: out[0] = int(t)
    return out
RP = mj.cert_primes(1)[0]
jobs = []                                         # (label, plat, n, kind, p, [points])
for tag, knot, b, w, bot, top, nn, f, ch in PLATS:
    for n in range(nn):
        jobs.append(('%s n=%d random' % (knot, n), (tag, b, w, bot, top, f, ch), n, 'random', RP,
                     mj.points_for_prime(RP, n + 1, 2, 5, b=b)))
        G = GO[b - 1][n]
        for K, kind in ((G - 1, 'order G-1'), (G, 'order G'), (G + 1, 'order G+1')):
            if K < 2: continue
            pk, pts = order_points(K)
            jobs.append(('%s n=%d %s=%d' % (knot, n, kind, K), (tag, b, w, bot, top, f, ch), n, kind, pk,
                         pts if kind == 'order G+1' else pts[:1]))
tprimes = sorted({j[4] for j in jobs})
src = ['import JonesRec.Engine.Plat.Algorithm', 'import Mathlib.Tactic.NormNum.Prime', '', 'namespace JonesRec.Engine.Plat', '']
for i, pk in enumerate(tprimes):
    src += ['abbrev PT%d : ℕ := %d' % (i, pk), 'instance : Fact (Nat.Prime PT%d) := ⟨by norm_num⟩' % i]
for label, (tag, b, w, bot, top, f, ch), n, kind, pk, pts in jobs:
    src.append('#eval ("%s", (%s : List (ZMod PT%d)).map fun a => (EngineP.jones a (⟨%d, %s, %s, %s⟩ : Plat) %d).val)'
               % (label, pts, tprimes.index(pk), b, w, bot, top, n))
src += ['', 'end JonesRec.Engine.Plat', '']
tmp = tempfile.mkdtemp(prefix='jonesrec_plat_'); path = os.path.join(tmp, 'PlatCheck.lean')
open(path, 'w').write('\n'.join(src))
try: LE = lean_values(path)
finally: shutil.rmtree(tmp, ignore_errors=True)
stored = {}
mirror_bad, stored_bad, info = [], [], collections.Counter()
for label, (tag, b, w, bot, top, f, ch), n, kind, pk, pts in jobs:
    py = [plat_J(mj.ModPoints(pk, np.array(pts, dtype=np.int64)), fn, w, b, n, bot, top)[1] for _, fn in PLAT_ENGINES]
    if not (LE.get(label) == py[0] == py[1] == py[2]): mirror_bad.append(label)
    if f not in stored: stored[f] = json.load(open(os.path.join(ROOT, f)))['values']
    ok = [v == stored_at(parse_q(stored[f][str(n + 1)]['J_normalised_q']), ch, pk, a) for v, a in zip(py[0], pts)]
    if kind in ('random', 'order G+1'):
        if not all(ok): stored_bad.append(label)
    else: info[kind] += len(ok); info[kind + ' stored'] += sum(ok)
report("EngineP.jones == dense == sparse (both 6j modes), %d batches" % len(jobs), not mirror_bad,
       '%d points; random at p=%d, order G-1, G, G+1 at p ~ 4e4%s' % (sum(len(j[5]) for j in jobs), RP,
                                                                   ('; differs: ' + ', '.join(mirror_bad)) if mirror_bad else ''))
report("random and order-(platGenOrder+1) points: == stored J/[N](q)", not stored_bad,
       ('differs: ' + ', '.join(stored_bad)) if stored_bad else
       '(outside EngineGenericP, not asserted: order G-1 %d/%d, order G %d/%d equal it)'
       % (info['order G-1 stored'], info['order G-1'], info['order G stored'], info['order G']))

# ---------------------------------------------------------------------------------------------------------------
# The m-strand certified path.  A --certify run on m != 3 strands (and on 3 with --nested) evaluates the Markov closure
# as the nested 2m-plat (markov_to_plat: cups and caps (i, 2m+1-i)) on the sparse plat engine with the direct 6j
# families, MJ_PLAT_SIXJ = direct forced -- engine_pinned(nested=True) -- and instantiates pipeline_sound_sharpM, whose
# hval compares those values with EngineP.jones on Plat.ofBraid (k+1) w.  So here residue_values runs exactly as
# --certify runs it (certify_window with m, seed 1, chunk 4096, the direct families) at the first two certification
# primes, for knot words on m = 2, 3 (nested), 4, 5 and 6 strands (plats with b = m = 2..6 bridges), and Lean's
# EngineP.jones on Plat.ofBraid m w is evaluated at points spread through each batch.  The Karatsuba and batched
# inversion branches are counted as above.
M_WORDS = (('3_1 on 2 strands', 2, [1, 1, 1], 3), ('4_1 nested, 3 strands', 3, [1, -2, 1, -2], 3),
           ('6_1 on 4 strands', 4, [1, 1, 2, -1, -3, 2, -3], 2), ('8_1 on 5 strands', 5, [1, 1, 2, -1, 2, 3, -2, -4, 3, -4], 2),
           ('10_1 on 6 strands', 6, [1, 1, 2, -1, 2, 3, -2, 3, 4, -3, -5, 4, -5], 1))
hits = collections.Counter(); mcases = []; engines = set()
_plat_sixj = mj.PLAT_SIXJ
mj.inv_vec, mj.matmul_mod, mj.PLAT_SIXJ = counted_inv_vec, counted_matmul_mod, 'direct'
try:
    for label, m, w, nm in M_WORDS:
        pres = {'nested': True} if m == 3 else None
        assert mj.is_knot_word_m(w, m) and mj.markov_nested(m, pres) and mj.engine_pinned(nested=True)
        engines.add(mj.closure_engine('markov', m, True, 1, pres))
        for pc in CERT_P:
            for n in range(nm + 1):
                lo, hi = mj.certify_window(w, n, m=m); count = hi - lo + 1 + 8
                q_pts, vals = mj.residue_values(w, m, n, 'markov', pc, count, 1, 4096, True, pres)
                pts = mj.points_for_prime(pc, n + 1, count, 1, b=m)
                assert len(vals) == count and q_pts == [pow(a, pc - 5, pc) for a in pts]
                idx = sorted({0, 1, count // 2, count - 1})
                mcases.append(('cert m=%d p=%d %s n=%d K=%d' % (m, pc, label.split()[0], n, count), pc, m, w, n,
                               [pts[i] for i in idx], [vals[i] for i in idx]))
finally:
    mj.inv_vec, mj.matmul_mod, mj.PLAT_SIXJ = _inv_vec, _matmul_mod, _plat_sixj
print("\nm-strand certified path (residue_values, route markov, MJ_PLAT_SIXJ=direct) vs Lean EngineP.jones (Plat.ofBraid)")
report("m-strand path: the sparse engine, direct 6j families", engines == {'nested plat, plat_closure_sparse (direct 6j)'},
       '; '.join(sorted(engines)))
report("m-strand path: 31-bit primes, Karatsuba matmul", hits['matmul Karatsuba'] > 0 and hits['matmul single'] == 0,
       '%d matmuls' % hits['matmul Karatsuba'])
report("m-strand path: batched inv_vec exercised", hits['inv_vec batched'] > 0,
       '%d batched, %d scalar inversions' % (hits['inv_vec batched'], hits['inv_vec scalar']))
src = ['import JonesRec.Engine.Plat.Algorithm', 'import Mathlib.Tactic.NormNum.Prime', '', 'namespace JonesRec.Engine.Plat', '']
for i, pc in enumerate(CERT_P):
    src += ['abbrev PC%d : ℕ := %d' % (i, pc), 'instance : Fact (Nat.Prime PC%d) := ⟨by norm_num⟩' % i]
for label, pc, m, w, n, pts, _ in mcases:
    src.append('#eval ("%s", (%s : List (ZMod PC%d)).map fun a => (EngineP.jones a (Plat.ofBraid %d %s) %d).val)'
               % (label, str(pts), CERT_P.index(pc), m, str(w), n))
src += ['', 'end JonesRec.Engine.Plat', '']
tmp = tempfile.mkdtemp(prefix='jonesrec_certm_'); path = os.path.join(tmp, 'CertCheckM.lean')
open(path, 'w').write('\n'.join(src))
try: LM = lean_values(path)
finally: shutil.rmtree(tmp, ignore_errors=True)
bad = [label for label, pc, m, w, n, pts, vals in mcases if LM.get(label) != vals]
report("m-strand path: residue_values == EngineP.jones", not bad,
       '%d batches, %d points, m = %s%s' % (len(mcases), sum(len(c[5]) for c in mcases),
                                           ', '.join(str(x[1]) for x in M_WORDS), ('; differs: ' + ', '.join(bad)) if bad else ''))

print("\nthe engine matches its Lean specification" if ok_all else "\nENGINE DIFFERS FROM THE LEAN SPECIFICATION")
sys.exit(0 if ok_all else 1)
