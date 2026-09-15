#!/usr/bin/env sage -python
"""
AJ reconstruction, ported from apoly/Jones Recurrence/aj_reconstruction/scripts/rec_a_crt.py
(orig/), with the coloured Jones values read from the skein engine's JSON instead of being
generated from a stored Habiro recurrence.

Ansatz (recover_ahat convention):  sum_{b=0..ORDER} sum_{j=0..DMAX} u_bj(q) q^{n j} J(n+1+b) = 0
for every window n >= 0 (0-indexed: n = 0 <-> J(1)), M = q^n.  Each u_bj(q) is supported on a
tilted band of q-exponents e in [c(b,j) - W, c(b,j) + W], c = SLOPE*j + ISLOPE*b + OFF.  One
window is one Laurent-polynomial identity in q; its q-powers are the rows of an integer matrix
over the unknowns u_bj[e].  For each prime p the right kernel over GF(p) is computed and the
"minimal element" (lowest M-degree, then lowest q-exponent) extracted; the coefficients are
lifted by CRT and rational reconstruction, and the operator is validated by exact annihilation
of ALL windows including the ones not used in the fit.

    sage -python rec_a.py ../out/6_1_cjones.json 5 --dmax=28 --nfit=40
    sage -python rec_a.py ../out/8_5_cjones.json 13 --dmax=60 --cells=polygon.json

Options: --dmax=D (M-degree box), --slope=S --islope=S --off=O --w=W (band), --nfit=NF (values used
for the fit; the rest are held out), --nprimes=k, --cells=FILE (JSON list of allowed (b, j) cells,
e.g. the Newton polygon of (L-1)*A_K*content), --out=FILE.
"""
import sys, time, json
import numpy as np
from sage.all import GF, ZZ, QQ, Matrix, CRT_list, lcm, gcd
from sage.arith.misc import rational_reconstruction

path = sys.argv[1]; ORDER = int(sys.argv[2])
opt = lambda k, d, f=int: next((f(a.split('=')[1]) for a in sys.argv if a.startswith(k)), d)
DMAX = opt('--dmax=', ORDER + 2); SLOPE = opt('--slope=', 4.8, float)
ISLOPE = opt('--islope=', 0.0, float); OFF = opt('--off=', 0.0, float)
W = opt('--w=', 20); NFIT = opt('--nfit=', 0); NPRIMES = opt('--nprimes=', 12)
CELLS = opt('--cells=', None, str); OUT = opt('--out=', None, str)
PRIMES = [8388593, 8388587, 8388581, 8388571, 8388547, 8388539, 8388473,
          8388461, 8388451, 8388449, 8388427, 8388409]

# ---- J(1..NJ) from the JSON: value strings "c*q^e + ..." ----
import re
def parse(s):
    d = {}
    for m in re.finditer(r'([+-]?)\s*(\d+)?\s*\*?\s*(q)?(?:\^(-?\d+))?', s.replace(' ', '')):
        sign, coef, qq, ex = m.groups()
        if not (coef or qq): continue
        c = int(coef) if coef else 1
        if sign == '-': c = -c
        e = int(ex) if ex else (1 if qq else 0)
        d[e] = d.get(e, 0) + c
    return {e: c for e, c in d.items() if c}
data = json.load(open(path))['values']
NJ = max(int(k) for k in data)
assert all(str(n) in data for n in range(1, NJ + 1)), "missing colours"
Jseq = [parse(data[str(n)]['J_normalised_q']) for n in range(1, NJ + 1)]
NFIT = NFIT or NJ
print(f"{path}: J(1..{NJ}); fit on {NFIT}, held out {NJ - NFIT}; order {ORDER}, dmax {DMAX}, band W={W} slope={SLOPE}", flush=True)

allowed = None
if CELLS:
    allowed = set(tuple(c) for c in json.load(open(CELLS)))
def erange(i, j):
    c = int(round(SLOPE * j + ISLOPE * i + OFF)); return range(c - W, c + W + 1)
cols = [(i, j, e) for i in range(ORDER + 1) for j in range(DMAX + 1) if allowed is None or (i, j) in allowed for e in erange(i, j)]
cidx = {c: t for t, c in enumerate(cols)}
EMAX = max(e for (_, _, e) in cols); EMIN = min(e for (_, _, e) in cols)

def build_matrix(J, wins):
    Pmin = [min(min(J[k + i]) for i in range(ORDER + 1)) for k in range(wins)]
    base = [0]
    for k in range(wins):
        hi = max(max(J[k + i]) for i in range(ORDER + 1)) + (EMAX - EMIN) + k * DMAX
        base.append(base[-1] + (hi - Pmin[k] + 1))
    Jarr = [(np.fromiter(d.keys(), int), np.fromiter(d.values(), np.int64)) for d in J]
    A = np.zeros((base[-1], len(cols)), dtype=np.int64)
    for k in range(wins):
        for i in range(ORDER + 1):
            jexp, jval = Jarr[k + i]
            for j in range(DMAX + 1):
                bj = base[k] + k * j - Pmin[k] - EMIN
                for e in erange(i, j):
                    t = cidx.get((i, j, e))
                    if t is None: continue
                    A[jexp + bj + e, t] += jval
    return A

t0 = time.time()
A = build_matrix(Jseq, NFIT - ORDER)
print(f"integer matrix {A.shape[0]}x{A.shape[1]} built ({time.time()-t0:.0f}s), {len(cols)} unknowns, {A.nbytes/1e9:.2f} GB", flush=True)

def minimal_element(F):
    M = Matrix(F, (A % F.characteristic()))
    Kk = M.right_kernel().basis_matrix()
    if Kk.nrows() == 0: return None, None
    for jm in range(DMAX + 1):
        cs = [t for t, (i, j, e) in enumerate(cols) if j > jm]
        Ln = Kk.matrix_from_columns(cs).left_kernel() if cs else Kk.row_space()
        if Ln.dimension() > 0:
            D0 = jm; Kd = (Ln.basis_matrix() * Kk) if cs else Kk; break
    for em in sorted({e for (i, j, e) in cols}):
        cs = [t for t, (i, j, e) in enumerate(cols) if e > em]
        Ln2 = Kd.matrix_from_columns(cs).left_kernel() if cs else Kd.row_space()
        if Ln2.dimension() > 0:
            Kmin = (Ln2.basis_matrix() * Kd) if cs else Kd; E0 = em; break
    Kmin = Kmin.echelon_form()
    return Kmin[0], (D0, E0, Kmin.nrows(), Kk.nrows())

vecs = {}; ref = None; info = None
for p in PRIMES[:NPRIMES]:
    t1 = time.time()
    v, inf = minimal_element(GF(p))
    if v is None: print(f"  p={p}: no kernel ({time.time()-t1:.0f}s)", flush=True); continue
    info = inf
    if ref is None: ref = max((t for t in range(len(cols)) if v[t] != 0), key=lambda t: cols[t])
    vecs[p] = v / v[ref]
    print(f"  p={p}: kernel dim {inf[3]}, minimal subspace dim {inf[2]}, qN-deg {inf[0]} ({time.time()-t1:.0f}s)", flush=True)
good = list(vecs)
if not good: print("no minimal element"); sys.exit()
D0, E0, kdim, fulldim = info
Np = 1
for p in good: Np *= p
u = {}
for t in range(len(cols)):
    x = ZZ(CRT_list([int(vecs[p][t]) for p in good], list(good)))
    try: val = QQ(rational_reconstruction(x, ZZ(Np)))
    except Exception: val = QQ(x - Np if x > Np // 2 else x)
    if val != 0: u[cols[t]] = val
den = lcm([v.denominator() for v in u.values()] or [1]); u = {k: ZZ(v * den) for k, v in u.items()}
g = gcd(list(u.values())) or 1; u = {k: ZZ(v // g) for k, v in u.items()}
op_order = max(i for (i, j, e) in u); Mdeg = max(j for (i, j, e) in u)
print(f"CRT ~2^{ZZ(Np).nbits()} over {len(good)} primes; operator order {op_order}, qN-deg {Mdeg}, {len(u)} q-terms in {len({(i,j) for (i,j,e) in u})} cells", flush=True)

def annihilates(J, wins):
    for k in range(wins):
        acc = {}
        for (i, j, e), cc in u.items():
            for pw, jc in J[k + i].items():
                ex = e + k * j + pw; acc[ex] = acc.get(ex, 0) + cc * jc
        if any(v != 0 for v in acc.values()): return False, k
    return True, wins
okfit, _ = annihilates(Jseq, NFIT - op_order)
okall, kbad = annihilates(Jseq, NJ - op_order)
print(f"annihilates fit windows: {okfit}; ALL {NJ-op_order} windows incl. held out: {okall}" + ("" if okall else f" (fails at window {kbad})"), flush=True)
valid = bool(okfit) and bool(okall) and kdim == 1
print(f"==> rec_A VALID (minimal subspace dim 1, annihilates held-out J): {valid}", flush=True)
# classical limit: q -> 1 per cell
cl = {}
for (i, j, e), cc in u.items(): cl[(i, j)] = cl.get((i, j), 0) + cc
cl = {k: v for k, v in cl.items() if v}
print("classical limit (q=1), cells (L-power b, M^2-power j) -> coefficient:", len(cl), "cells")
print("   " + " + ".join(f"{v}*M^{2*j}*L^{b}" for (b, j), v in sorted(cl.items())[:40]) + (" ..." if len(cl) > 40 else ""))
if OUT:
    json.dump({'order': int(op_order), 'Mdeg': int(Mdeg), 'valid': valid, 'kernel_dim': int(fulldim), 'minimal_dim': int(kdim),
               'coefficients': [[int(i), int(j), int(e), int(c)] for (i, j, e), c in sorted(u.items())],
               'classical_limit': [[int(b), int(j), int(v)] for (b, j), v in sorted(cl.items())]}, open(OUT, 'w'), indent=1)
