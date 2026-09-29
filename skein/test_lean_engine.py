"""The Python engine against its Lean executable specification, number for number.

lean/JonesRec/Engine/Algorithm.lean writes the whole per-colour computation -- quantum integers, theta nets,
tetrahedra, recoupling coefficients, twists, the 6j tables (direct and by the row recurrence), the braid generators,
the Markov closure and the normalisation to J(N)/[N] -- as Lean functions, and its optimisations are theorems there.
This test runs that file over GF(65537) at the point A = 2376 and checks that skein/modjones.py produces the same
numbers at the same point.  It then runs the path a --certify run takes -- residue_values at the first two 31-bit
certification primes, on the batches of points --certify draws (so matmul_mod's Karatsuba branch and inv_vec's batched
branch) -- for 4_1 and 8_5 at n = 0..4, and checks points spread through each batch against Lean's jonesEval, written
to a temporary Lean file.  A Lean value is what the mathematics says; a Python value is what the engine computes;
the test is the bridge between "the algorithm is verified" and "this code implements it".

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

print("\nthe engine matches its Lean specification" if ok_all else "\nENGINE DIFFERS FROM THE LEAN SPECIFICATION")
sys.exit(0 if ok_all else 1)
