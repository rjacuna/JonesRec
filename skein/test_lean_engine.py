"""The Python engine against its Lean executable specification, number for number.

lean/JonesRec/Engine/Algorithm.lean writes the whole per-colour computation -- quantum integers, theta nets,
tetrahedra, recoupling coefficients, twists, the 6j tables (direct and by the row recurrence), the braid generators,
the Markov closure and the normalisation to J(N)/[N] -- as Lean functions, and its optimisations are theorems there.
This test runs that file over GF(65537) at the point A = 2376 and checks that skein/modjones.py produces the same
numbers at the same point.  A Lean value is what the mathematics says; a Python value is what the engine computes;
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


def lean_values():
    """{label: data} from every `#eval ("label", ...)` line the spec prints.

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
    r = subprocess.run([lean, 'JonesRec/Engine/Check.lean'], cwd=ldir, capture_output=True, text=True,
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
        raise SystemExit("the Lean specification did not compile or printed nothing")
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

print("\nthe engine matches its Lean specification" if ok_all else "\nENGINE DIFFERS FROM THE LEAN SPECIFICATION")
sys.exit(0 if ok_all else 1)
