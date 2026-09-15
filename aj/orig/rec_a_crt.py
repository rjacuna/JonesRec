"""Recover rec_A (the non-commutative A-polynomial / colored-Jones recurrence)
by the SAME method as rec_C: multi-prime CRT (numpy build-once) + minimal-element
extraction on a plane band.  The J-data is GENERATED from the stored rec_C
(extend_C + J_from_C), so windows are unlimited.

Ansatz (recover_ahat convention):  sum_{b,j} u_bj(q) q^{n j} J(n+1+b) = 0,  M=q^n,
0-indexed window n (n=0 <-> J(1)).  Operator stored in ore_N: sum_b P_b(qN) QqN^b.

VALIDATE: the recovered operator must annihilate the whole generated J-sequence
INCLUDING held-out windows (J beyond the fit set).

Usage: sage -python rec_a_crt.py <knot> <order> [--dmax=Mdeg] [--slope=S]
        [--islope=S] [--off=O] [--w=W] [--nj=NJ] [--nfit=NF] [--persist]
"""
import sys, time
import numpy as np
sys.path.insert(0, "/Users/drakezhard/Projects/apoly/Jones Recurrence")
from habiro_lab import db
from habiro_lab._serialize import op_signature, op_from_str_k
from habiro_lab.ring import base_ring, ore_N
from habiro_lab.extend import extend_C
from habiro_lab.habiro import J_from_C
from sage.all import GF, ZZ, QQ, Matrix, CRT_list, LaurentPolynomialRing, lcm, gcd

KNOT = sys.argv[1]; ORDER = int(sys.argv[2])
opt = lambda k, d, f=int: next((f(a.split('=')[1]) for a in sys.argv if a.startswith(k)), d)
DMAX = opt('--dmax=', ORDER + 2); SLOPE = opt('--slope=', 4.8, float)
ISLOPE = opt('--islope=', 0.0, float); OFF = opt('--off=', 0.0, float)
W = opt('--w=', 20); NJ = opt('--nj=', 34); NFIT = opt('--nfit=', 0)
NPRIMES = opt('--nprimes=', 12); PERSIST = '--persist' in sys.argv
PRIMES = [8388593, 8388587, 8388581, 8388571, 8388547, 8388539, 8388473,
          8388461, 8388451, 8388449, 8388427, 8388409]
Lr = base_ring().L; q = Lr.gen()

# ---- generate J(1..NJ) from stored rec_C ----
recC = op_from_str_k(db.get_recurrence(KNOT, 'C')['operator'])
Ckall = db.load_c_values(KNOT)
Cdict = {k: Ckall[k] for k in range(len(Ckall))}
extend_C(recC, Cdict, NJ + 2)
Jseq = [Lr(J_from_C(n, Cdict)).dict() for n in range(1, NJ + 1)]   # 0-indexed: Jseq[m]=J(m+1)
NFIT = NFIT or NJ
print(f"{KNOT}: generated J(1..{NJ}) from rec_C; fit on {NFIT}", flush=True)

def erange(i, j):
    c = int(round(SLOPE * j + ISLOPE * i + OFF)); return range(c - W, c + W + 1)
cols = [(i, j, e) for i in range(ORDER + 1) for j in range(DMAX + 1) for e in erange(i, j)]
EMAX = max((max(erange(i, j)) for i in range(ORDER + 1) for j in range(DMAX + 1)), default=0)
EMIN = min((min(erange(i, j)) for i in range(ORDER + 1) for j in range(DMAX + 1)), default=0)
cidx = {c: t for t, c in enumerate(cols)}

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
                    A[jexp + bj + e, cidx[(i, j, e)]] += jval
    return A

t0 = time.time()
A = build_matrix(Jseq, NFIT - ORDER)
print(f"integer matrix {A.shape[0]}x{A.shape[1]} built ({time.time()-t0:.0f}s), {len(cols)} cols", flush=True)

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
    return Kmin[0], (D0, E0, Kmin.nrows())

vecs = {}; ref = None; info = None
for p in PRIMES[:NPRIMES]:
    v, inf = minimal_element(GF(p))
    if v is None: print(f"  p={p}: no kernel", flush=True); continue
    info = inf
    if ref is None: ref = max((t for t in range(len(cols)) if v[t] != 0), key=lambda t: cols[t])
    vecs[p] = v / v[ref]
good = list(vecs)
if not good: print("no minimal element"); sys.exit()
D0, E0, kdim = info
print(f"minimal subspace dim {kdim}; qN-deg {D0}, "
      f"{sum(1 for x in vecs[good[0]] if x!=0)} nonzero, {len(good)} primes ({time.time()-t0:.0f}s)", flush=True)
Np = 1
for p in good: Np *= p
from sage.arith.misc import rational_reconstruction
u = {}
for t in range(len(cols)):
    x = ZZ(CRT_list([int(vecs[p][t]) for p in good], list(good)))
    try: val = QQ(rational_reconstruction(x, ZZ(Np)))
    except Exception: val = QQ(x - Np if x > Np // 2 else x)
    if val != 0: u[cols[t]] = val
den = lcm([v.denominator() for v in u.values()] or [1]); u = {k: ZZ(v * den) for k, v in u.items()}
g = gcd(list(u.values())) or 1; u = {k: ZZ(v // g) for k, v in u.items()}
op_order = max(i for (i, j, e) in u); Mdeg = max(j for (i, j, e) in u)
print(f"CRT ~2^{ZZ(Np).nbits()}; operator order {op_order}, qN-deg {Mdeg}, {len(u)} coeffs", flush=True)

# ---- VALIDATE: annihilate ALL windows (incl. held-out J beyond fit) ----
def annihilates(J, wins):
    for k in range(wins):
        acc = {}
        for (i, j, e), cc in u.items():
            for p, jc in J[k + i].items():
                ex = e + k * j + p; acc[ex] = acc.get(ex, 0) + cc * jc
        if any(v != 0 for v in acc.values()): return False, k
    return True, wins
okfit, _ = annihilates(Jseq, NFIT - op_order)
okall, kbad = annihilates(Jseq, NJ - op_order)
print(f"annihilates fit windows: {okfit}; ALL {NJ-op_order} windows (incl held-out): {okall}"
      + ("" if okall else f" (fails at window {kbad})"), flush=True)

# ---- assemble ore_N operator and persist ----
ON = ore_N(); qN = ON.var; QqN = ON.shift; qq = base_ring().q
def cellK(i, j): return sum(cc * qq**e for (ii, jj, e), cc in u.items() if ii == i and jj == j)
T = sum(sum(cellK(i, j) * qN**j for j in range(Mdeg + 1)) * QqN**i for i in range(op_order + 1))
valid = bool(okfit) and bool(okall) and kdim == 1
print(f"==> rec_A({KNOT}) VALID (dim-1 minimal + annihilates held-out J): {valid}", flush=True)
if valid and PERSIST:
    db.put_recurrence(KNOT, 'A', str(T), signature=op_signature(T),
                      ord_shift=op_order, deg_var=int(Mdeg), n_values_used=NJ)
    print(f"PERSISTED rec_A({KNOT}) order {op_order}, qN-deg {Mdeg}", flush=True)
