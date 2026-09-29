#!/usr/bin/env python3
"""
Coloured Jones polynomials by Kauffman-Lins recoupling with the Kauffman variable A specialised to
K points of GF(p) at once (numpy vectors), interpolation in q = A^-4, Chinese remaindering over primes.
Same skein-theoretic evaluation as recoupling.py (twists, 6j-symbols, Markov / plat closures).

Fast path (default):
  * the 6j matrices U[c,e] = {n n c; n j e} are built row by row from the three-term recurrence in c
        x(e) U[c,e] = a_c U[c+2,e] + b_c U[c,e] + g_c U[c-2,e],   x(e) = A^{2e+2} + A^{-2e-2}
    (tridiagonality of the (2,3)-Casimir in the (1,2)-fusion basis); the coefficients are solved per
    evaluation point from three directly computed entries and every row is verified against a fourth;
  * sigma_2 = U diag(w) U^T diag(D) (the inverse 6j matrix is U rescaled by theta/Delta weights);
  * braid words act by batched matrix products over GF(p) done as three float64 BLAS matmuls (16-bit limbs);
  * interpolation is vectorised Newton on a q-degree window: by default Le's degree bound with its centre, from the
    circle counts sA, sB of the all-A / all-B states of the closure actually evaluated (le_window_a), about half the
    points of the symmetric breadth window [-E, E] (--sym-window); an explicit window with --qdeg.  For a 3-strand
    knot word the centred window is a theorem (lean/JonesRec/Recon/LeWindow.lean: jonesQ_supportedIn_le), and so is it
    for a knot word on any other number of strands (Recon/Le/WindowM.lean: jonesQM_supportedIn_le) and, as
    [qLoP, qHiP], for a plat knot with the plat parity (Recon/Le/WindowP.lean: jonesQP_supportedIn_le), so a failed
    interpolation there means the engine is wrong, and it raises (LE_FAILURE_RAISES).  Elsewhere (links, and plats
    outside that scope) the window is a heuristic: on failure the run falls back to the symmetric window
    (window_kind 'sym'), then to it widened 2x, 4x, 8x ('widened').

Braids on any number of strands: --braid W --strands m evaluates the Markov closure of W.  At m = 3 that is the
3-strand Markov engine; at every other m it is the plat closure of the same word on 2m strands with nested cups and
caps (i, 2m+1-i) (markov_to_plat: the same diagram, writhe = exponent sum, b = m bridges for the point filter), by the
general plat engine.  The plat engine for b >= 3 (and the plat2b route) is plat_closure_sparse, which stores only the
admissible comb label sequences and gives the same values as the dense plat_closure_general; MJ_PLAT_SIXJ=direct builds
its 6j families entry by entry (the algorithm of the engine's Lean mirror EngineP, lean/JonesRec/Engine/Plat/Algorithm.lean).
Its first window is Le's centred window from the nested plat's circle counts (le_window_m).  --nested evaluates a
3-strand braid the same way (the nested 6-plat) instead of by the 3-strand engine.

Certification (--certify, 3-strand knot words, the scope of lean/JonesRec/Recon): Le's centred window, proved in Lean
(qLo, qHi), with the proved linear-exponent coefficient bound B = jonesCoeffBoundLin w n = (n+1)^2 3^(n|w|)
(lean/JonesRec/Recon/CoeffLin.lean), primes until prod p > 2B, every per-prime interpolant checked at all its points
and the CRT lift checked against every residue, numpy backend and fast paths only: the hypotheses of
pipeline_sound_sharp (lean/JonesRec/Recon/SharpSound.lean).  When the Lean toolchain and the built library are
present, a small Lean file is written for the actual word, colours and primes and run with `lean` (lean_check_run):
IsKnotWord w and the window values qLo w n, qHi w n by decide, each prime by norm_num, the primes distinct and
2 * jonesCoeffBoundLin w n < prod p by decide; lean_checked records the outcome (true / false; null without the
toolchain or the built library), and a colour is certified only when it is true: a failed or missing check leaves it
uncertified (cert_conditions still shows which Python checks held).  --certify recomputes a colour that an --out file
holds without certified and lean_checked both true.  An --out file is resumed only if it records this run's word,
strands, route (and plat presentation); one of another presentation is refused, and one recording no word (another
tool's) is resumed from with none of its colours counted as certified.  Each JSON entry records window, window_kind,
generic_K, primes_used, certified, cert_theorem, cert_conditions, bound_bits, backend, and under --certify
lean_checked.

Certification on any other number of strands m = k + 1 (--certify with --strands m != 3, or m = 3 with --nested; knot
words, m >= 2): the nested 2m-plat Plat.ofBraid m w on the sparse plat engine with the direct 6j families (forced;
MJ_PLAT_SIXJ set to anything else is refused), Le's window [qLoM k w n, qHiM k w n] (Recon/Le/WindowM.lean), the bound
jonesCoeffBoundLinM k w n = (n+1)^k 3^(n|w|) (Recon/CoeffLinM.lean), points with [j] != 0 for j <= generic_K(N, m),
which is at least platGenOrder m n = m n + 1 (EngineGenericP; asserted), the same all-points and lift checks: the
hypotheses of pipeline_sound_sharpM (lean/JonesRec/Recon/SharpSoundM.lean).  Its per-run Lean file imports
SharpSoundM.lean and proves Valid k w, IsKnotWordM k w, qLoM / qHiM, each prime, distinctness and
2 * jonesCoeffBoundLinM k w n < prod p.  That the Python plat engine computes EngineP.jones is tested
(skein/test_lean_engine.py), not proved, as for the 3-strand engine.

Plats (--bridge: the two-bridge 4-plat, route 'plat'; --plat2b: spherogram's 2b-plat, and --plat W --bottom ...
--top ...: a plat given explicitly, both route 'plat2b'; any non-crossing cups and caps).  --engine-mirror (implied by
--certify) runs every plat closure on the sparse plat engine with the direct 6j families, the algorithm of Lean's
EngineP (Engine/Plat/Algorithm.lean); without it the 4-plat runs plat_closure_fast, the recurrence-based BraidRep
engine (the same values: skein/test_plat_cert.py).  Every plat run interpolates first on Le's plat window
[qLoP, qHiP] (certify_window_p; Recon/Le/WindowP.lean).  --certify on a plat knot (stage C2, CERT_THEOREMS_P): that
window, the sharp plat bound jonesCoeffBoundLinP = (n+1)^(b-1) 3^(n|w|) (Recon/CoeffLinP.lean), points with [j] != 0
for j <= generic_K(N, b), at least platGenOrder b n = b n + 1 (EngineGenericP; asserted), the engine mirror, the
all-points and lift checks: the hypotheses of pipeline_sound_sharpP (Recon/SharpSoundP.lean).  Its per-run Lean file
imports Recon/SharpSoundP.lean and proves IsPlatKnot P, PlatParity P (the plat parity is a hypothesis of the plat
theorems, decided per run: that every plat knot has it is not proved), platWrithe P = the writhe the framing used,
qLoP / qHiP, each prime, distinctness and 2 * jonesCoeffBoundLinP P n < prod p.  If Recon/SharpSoundP.lean is missing
from the checkout (plat_sharp_available), --certify falls back to stage C1: the crude plat bound
jonesCoeffBoundCrudeP = 3^(|w| n^2) 2^(n |Eword|) 4^((L-1) n) (Recon/Plat/Bound.lean) and pipeline_sound_q_leP
(Recon/Plat/QSound.lean), which the per-run file then imports; each colour records its bound level and the fallback
(cert_bound_level, cert_fallback).  Refused: links, pairings that are not non-crossing (--plat refuses them outright),
a failing parity, 2-plats, the recurrence 6j families.  Certified prime counts with the sharp bound at N = 10, 20, 30:
4_1 (4-plat) 2, 5, 7; 7_7 4, 7, 11; 8_9 4, 8, 13; 9_42 (6-plat) 5, 10, 14 (with the crude bound 19, 79, 180 for 4_1
and 42, 175, 401 for 9_42).  That the Python plat engine computes EngineP.jones is tested
(skein/test_lean_engine.py), not proved.

Certified prime counts (31-bit primes, prod p > 2B) for 8_5 at N = 10, 20, 30, 70: 4, 9, 13, 29 with
jonesCoeffBoundLin, against 35, 151, 348, 1957 with the crude jonesCoeffBound.

    sage -python modjones.py --braid "-1 2 2 2 -1 2 2 2" --strands 3 --nmax 40 --jobs 4 --out 8_5.json
    sage -python modjones.py --braid "-1 2 2 2 -1 2 2 2" --strands 3 --nmax 8 --certify
    sage -python modjones.py --braid "1 1 2 -1 -3 2 -3" --strands 4 --nmax 6 --certify
    sage -python modjones.py --bridge 6_1 --nmax 40
    sage -python modjones.py --bridge 4_1 --nmax 6 --certify
    sage -python modjones.py --plat "1 -4 -3 5 -3 -4 -4 3 -2" --bottom "1 4, 2 3, 5 6" --top "1 2, 3 4, 5 6" --nmax 4 --certify

Output per N: J_K(N)/[N] as an integer Laurent polynomial in q (Sage's convention, J_unknot = 1),
in Le's normalisation J_K(N) = [N] * that (q = A^-4).
"""
import sys, json, time, argparse, random
import os as _env
# One BLAS thread per process, unless the caller says otherwise.  This engine's parallelism is one process per batch
# of points, and OpenBLAS reads these variables when it loads, so a run that forks thirty workers on a thirty-two
# core machine would otherwise start thirty thread pools of thirty-two spinning threads each, with a GEMM buffer per
# thread.  Accelerate on macOS ignores them, which is why the effect only shows up on Linux hosts.  Set
# OMP_NUM_THREADS yourself before importing if you are running a single worker and want threaded BLAS.
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    _env.environ.setdefault(_v, '1')
import numpy as np

PRIMES = [2147483647, 2147483629, 2147483587, 2147483579, 2147483563, 2147483549, 2147483543, 2147483497,
          2147483489, 2147483477, 2147483423, 2147483399]

# Primes small enough that C (p-1)^2 stays under 2^53 for matrices up to a few thousand, so matmul_mod takes its
# single-matmul route.  Each carries ~22 bits instead of ~31, so about 1.4x as many are needed for the same CRT
# modulus -- a clear win while one matmul costs a third of three.  They mix freely with the large primes: CRT only
# requires the moduli be distinct, so residues already computed at 31-bit primes stay usable.
SMALL_PRIMES = [2097143, 2097133, 2097131, 2097097, 2097091, 2097083, 2097047, 2097041,
                2097031, 2097023, 2097013, 2096993]        # 21-bit: exact single matmul up to matrix size 2048

def inv_vec(x, p):
    """Modular inverses of an int64 array (nonzero entries).  Large arrays use Montgomery's batch trick along the first
    axis: one exponentiation per column of the last row of prefix products, three multiplications per element."""
    x = x % p
    # The batch branch below multiplies a prefix chain, so ONE zero poisons every entry after it rather than just
    # its own -- the scalar branch would return 0 for that entry alone.  Callers guarantee non-zero (the Kauffman
    # points are chosen so no quantum integer vanishes up to the colour in use), but the guarantee lives three
    # modules away, so check it here where the assumption is actually made.
    # The threshold is on T*K, not T: the prefix chain is T sequential numpy calls on K-vectors, and against one
    # vectorised exponentiation it only pays once K is large.  Measured crossover is around K = 24 to 32.
    if x.ndim >= 2 and x.shape[0] * x.shape[1] >= 256 and x.shape[0] >= 8:
        if not x.all(): raise ZeroDivisionError("inv_vec: batch inversion of an array containing zero")
        T = x.shape[0]; pre = np.empty_like(x); pre[0] = x[0]
        for i in range(1, T): pre[i] = pre[i - 1] * x[i] % p
        inv = inv_vec(pre[-1], p); out = np.empty_like(x)
        for i in range(T - 1, 0, -1):
            out[i] = inv * pre[i - 1] % p; inv = inv * x[i] % p
        out[0] = inv
        return out
    e = p - 2; r = np.ones_like(x); b = x
    while e:
        if e & 1: r = (r * b) % p
        b = (b * b) % p; e >>= 1
    return r

def pow_vec(x, e, p):
    r = np.ones_like(x); b = x % p
    while e:
        if e & 1: r = (r * b) % p
        b = (b * b) % p; e >>= 1
    return r

class ModPoints(object):
    """Arithmetic on numpy vectors over GF(p): all quantities are vectors indexed by the evaluation point."""
    def __init__(self, p, points):
        self.p = p; self.a = np.array(points, dtype=np.int64); self.K = len(points)
        self.cache = {}
        self.ainv = self.inv(self.a)
    def mul(self, x, y): return (x * y) % self.p
    def add(self, x, y): return (x + y) % self.p
    def sub(self, x, y): return (x - y) % self.p
    def neg(self, x): return (-x) % self.p
    def inv(self, x): return inv_vec(x, self.p)
    def scal(self, c): return np.full(self.K, c % self.p, dtype=np.int64)
    def apow(self, k):
        key = ('apow', k)
        if key not in self.cache:
            base = self.a if k >= 0 else self.ainv
            self.cache[key] = pow_vec(base, abs(k), self.p)
        return self.cache[key]
    def powv(self, x, e): return pow_vec(x, e, self.p)
    def qint(self, n):
        key = ('qint', n)
        if key not in self.cache:
            if n == 0: self.cache[key] = np.zeros(self.K, dtype=np.int64)
            else:
                # the denominator does not depend on n; inverting it is a full p-2 exponentiation, so do it once
                dkey = ('qint_den_inv',)
                if dkey not in self.cache: self.cache[dkey] = self.inv(self.sub(self.apow(2), self.apow(-2)))
                num = self.sub(self.apow(2 * n), self.apow(-2 * n))
                self.cache[key] = self.mul(num, self.cache[dkey])
        return self.cache[key]
    def qfact(self, n):
        key = ('qfact', n)
        if key not in self.cache:
            # upwards from the nearest cached factorial, not by recursion: that took one Python frame per factor, and a
            # cold start above colour ~1000 (a colour slice starting there, or a long extension) hit the interpreter's
            # recursion limit of 1000 -- 9_3's growth to colour 1220.  Same products in the same order.
            k = n
            while k > 0 and ('qfact', k - 1) not in self.cache: k -= 1
            if k == 0: self.cache[('qfact', 0)] = np.ones(self.K, dtype=np.int64); k = 1
            r = self.cache[('qfact', k - 1)]
            for x in range(k, n + 1):
                r = self.mul(r, self.qint(x)); self.cache[('qfact', x)] = r
        return self.cache[key]
    def qfact_inv(self, n):
        key = ('qfacti', n)
        if key not in self.cache: self.cache[key] = self.inv(self.qfact(n))
        return self.cache[key]
    def Delta(self, n):
        v = self.qint(n + 1)
        return v if n % 2 == 0 else self.neg(v)
    def Delta_inv(self, n):
        key = ('Deltai', n)
        if key not in self.cache: self.cache[key] = self.inv(self.Delta(n))
        return self.cache[key]
    def theta(self, a, b, c):
        key = ('theta', a, b, c)
        if key not in self.cache:
            m = (a + b - c) // 2; n = (b + c - a) // 2; q = (a + c - b) // 2
            v = self.mul(self.mul(self.qfact(m + n + q + 1), self.qfact(m)), self.mul(self.qfact(n), self.qfact(q)))
            v = self.mul(v, self.mul(self.qfact_inv(m + n), self.mul(self.qfact_inv(n + q), self.qfact_inv(m + q))))
            if (m + n + q) % 2: v = self.neg(v)
            self.cache[key] = v
        return self.cache[key]
    def theta_inv(self, a, b, c):
        key = ('thetai', a, b, c)
        if key not in self.cache: self.cache[key] = self.inv(self.theta(a, b, c))
        return self.cache[key]
    def tet(self, a, b, e, c, d, f):
        """Kauffman-Lins tetrahedron Tet[a b e; c d f], faces (a,d,e),(b,c,e),(a,b,f),(c,d,f)."""
        key = ('tet', a, b, e, c, d, f)
        if key in self.cache: return self.cache[key]
        a_i = [(a + d + e) // 2, (b + c + e) // 2, (a + b + f) // 2, (c + d + f) // 2]
        b_j = [(b + d + e + f) // 2, (a + c + e + f) // 2, (a + b + c + d) // 2]
        m = max(a_i); M = min(b_j)
        I = np.ones(self.K, dtype=np.int64)
        for bj in b_j:
            for ai in a_i: I = self.mul(I, self.qfact(bj - ai))
        E = np.ones(self.K, dtype=np.int64)
        for x in (a, b, c, d, e, f): E = self.mul(E, self.qfact_inv(x))
        s = np.zeros(self.K, dtype=np.int64)
        for k in range(m, M + 1):
            term = self.qfact(k + 1)
            for ai in a_i: term = self.mul(term, self.qfact_inv(k - ai))
            for bj in b_j: term = self.mul(term, self.qfact_inv(bj - k))
            s = self.add(s, term if k % 2 == 0 else self.neg(term))
        v = self.mul(self.mul(I, E), s)
        self.cache[key] = v
        return v
    def recouple(self, a, b, i, c, d, j):
        """{a b i; c d j}: (a,b)->i,(c,d)->i  ==>  (a,d)->j,(b,c)->j; = Tet[a d i; c b j] Delta_j / (theta(a,d,j) theta(b,c,j))"""
        key = ('6j', a, b, i, c, d, j)
        if key not in self.cache:
            if not (adm(a, b, i) and adm(c, d, i) and adm(a, d, j) and adm(b, c, j)):
                self.cache[key] = np.zeros(self.K, dtype=np.int64)
            else:
                v = self.mul(self.tet(a, d, i, c, b, j), self.Delta(j))
                v = self.mul(v, self.mul(self.theta_inv(a, d, j), self.theta_inv(b, c, j)))
                self.cache[key] = v
        return self.cache[key]
    def twist(self, a, b, c, sign):
        key = ('tw', a, b, c, sign)
        if key not in self.cache:
            e = (c * (c + 2) - a * (a + 2) - b * (b + 2)) // 2
            v = self.apow(e if sign > 0 else -e)
            if ((a + b - c) // 2) % 2: v = self.neg(v)
            self.cache[key] = v
        return self.cache[key]
    def fsandwich(self, x, y, n, sign):
        """(slow reference) sigma acting on the label c between x and y (all strands n): dict (c_old, c_new) -> vector."""
        key = ('F', x, y, n, sign)
        if key in self.cache: return self.cache[key]
        cs = [c for c in range(abs(x - n), x + n + 1, 2) if adm(c, n, y)]
        es = [e for e in range(0, 2 * n + 1, 2) if adm(x, e, y)]
        M = {}
        f1 = {(c, e): self.recouple(x, n, c, n, y, e) for c in cs for e in es}
        f2 = {(e, c): self.recouple(n, n, e, y, x, c) for c in cs for e in es}
        tw = {e: self.twist(n, n, e, sign) for e in es}
        for c in cs:
            for c2 in cs:
                s = np.zeros(self.K, dtype=np.int64)
                for e in es:
                    s = self.add(s, self.mul(self.mul(f1[(c, e)], tw[e]), f2[(e, c2)]))
                M[(c, c2)] = s
        self.cache[key] = (cs, M)
        return self.cache[key]

def adm(a, b, c):
    return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b

# ----------------------------------------------------------------------------------------------
# fast path
FALLBACKS = [0]
import os as _os
SIXJ_FAST = _os.environ.get('MJ_SIXJ', 'fast') != 'slow'

def sixj_rows(mp, n, j):
    """U[c,e] = {n n c; n j e} = recouple(n,n,c,n,j,e) as an int64 array (B, B', K), rows built by the
    three-term recurrence in c (see module docstring); returns (cs, es, U)."""
    p = mp.p; K = mp.K
    cs = [c for c in range(0, 2 * n + 1, 2) if adm(c, n, j)]
    es = [e for e in range(0, 2 * n + 1, 2) if adm(n, e, j)]
    B, Bp = len(cs), len(es)
    U = np.zeros((B, Bp, K), dtype=np.int64)
    direct = lambda c, e: mp.recouple(n, n, c, n, j, e)
    if B <= 2 or Bp < 4:
        for a, c in enumerate(cs):
            for b, e in enumerate(es): U[a, b] = direct(c, e)
        return cs, es, U
    for a in (0, 1):
        for b, e in enumerate(es): U[a, b] = direct(cs[a], e)
    x = np.stack([mp.add(mp.apow(2 * e + 2), mp.apow(-2 * e - 2)) for e in es])   # (Bp, K)
    sel = (0, 1, 2); ver = Bp - 1
    for a in range(2, B):
        c = cs[a]
        A1 = [direct(c, es[b]) for b in sel]                    # U[c, e_i]   (unknown coefficient a_c)
        B1 = [U[a - 1, b] for b in sel]                         # U[c-2, e_i] (b_c)
        G1 = [U[a - 2, b] for b in sel]                         # U[c-4, e_i] (g_c)
        R1 = [mp.mul(x[b], U[a - 1, b]) for b in sel]
        # Cramer's rule, vectorised over the points
        def det3(m):
            (m11, m12, m13), (m21, m22, m23), (m31, m32, m33) = m
            t1 = mp.mul(m11, mp.sub(mp.mul(m22, m33), mp.mul(m23, m32)))
            t2 = mp.mul(m12, mp.sub(mp.mul(m21, m33), mp.mul(m23, m31)))
            t3 = mp.mul(m13, mp.sub(mp.mul(m21, m32), mp.mul(m22, m31)))
            return mp.add(mp.sub(t1, t2), t3)
        rows = [(A1[i], B1[i], G1[i]) for i in range(3)]
        D = det3(rows)
        Da = det3([(R1[i], B1[i], G1[i]) for i in range(3)])
        Db = det3([(A1[i], R1[i], G1[i]) for i in range(3)])
        Dg = det3([(A1[i], B1[i], R1[i]) for i in range(3)])
        bad = (D == 0) | (Da == 0)
        if bad.any():
            FALLBACKS[0] += 1
            for b, e in enumerate(es): U[a, b] = direct(c, e)
            continue
        Dinv = mp.inv(D)
        ca = mp.mul(Da, Dinv); cb = mp.mul(Db, Dinv); cg = mp.mul(Dg, Dinv)
        cainv = mp.inv(ca)
        # U[c,e] = (x(e) U[c-2,e] - b U[c-2,e] - g U[c-4,e]) / a
        row = (x * U[a - 1] - cb[None, :] * U[a - 1]) % p
        row = (row - cg[None, :] * U[a - 2]) % p
        row = (row * cainv[None, :]) % p
        if not np.array_equal(row[ver], direct(c, es[ver])):
            FALLBACKS[0] += 1
            for b, e in enumerate(es): U[a, b] = direct(c, e)
            continue
        U[a] = row
    return cs, es, U

# ----------------------------------------------------------------------------------------------
# device backend for the braid action: MJ_BACKEND=mlx keeps the representation matrices on the Apple GPU (unified
# memory) and multiplies them exactly with 8-bit limbs in fp32 (16 products, inner dimension blocked at 256 so partial
# sums stay < 2^24), the seven limb-group sums accumulated in int32 and recombined mod p in one compiled int64 kernel.
# The 6j tables are still built on the CPU (sixj_rows) and copied once per (colour, j).
import os as _os
MJ_BACKEND = _os.environ.get('MJ_BACKEND', 'numpy').lower()
MJ_TET = _os.environ.get('MJ_TET', 'dev' if MJ_BACKEND in ('mlx', 'cupy', 'cupy_sim') else 'host')   # tetrahedra on the device?
if MJ_BACKEND == 'mlx':
    import mlx.core as mx
    def dev(a): return a if isinstance(a, mx.array) else mx.array(np.ascontiguousarray(a))
    def host(a): return np.array(a) if isinstance(a, mx.array) else a
    def _recombine(*G, p=0):
        acc = None
        for s_, g in enumerate(G):
            term = (g.astype(mx.int64) % p) * ((1 << (8 * s_)) % p) % p
            acc = term if acc is None else (acc + term) % p
        return acc
    _RECOMB = {}
    def matmul_dev(p, X, Y):
        """(K,a,b)@(K,b,c) mod p on the device for int64 mlx arrays, p < 2^31, exact."""
        if p not in _RECOMB:
            _RECOMB[p] = mx.compile(lambda *G: _recombine(*G, p=p))
        rec = _RECOMB[p]; b = X.shape[-1]
        Xl = [((X >> (8 * i)) & 255).astype(mx.float32) for i in range(4)]
        Yl = [((Y >> (8 * j)) & 255).astype(mx.float32) for j in range(4)]
        acc = None
        for k0 in range(0, b, 256):
            k1 = min(k0 + 256, b); G = [None] * 7
            for i in range(4):
                for j in range(4):
                    P = (Xl[i][..., :, k0:k1] @ Yl[j][..., k0:k1, :]).astype(mx.int32)
                    G[i + j] = P if G[i + j] is None else G[i + j] + P
            r = rec(*G); acc = r if acc is None else (acc + r) % p
        return acc
    def transpose12(a): return mx.transpose(a, (0, 2, 1))
    _EYE = {}
    def eye_dev(K, B):
        if (K, B) not in _EYE: _EYE[(K, B)] = mx.array(np.broadcast_to(np.eye(B, dtype=np.int64)[None], (K, B, B)).copy())
        return _EYE[(K, B)]
    def trace_dev(R, p): return host(mx.sum(mx.sum(R * eye_dev(R.shape[0], R.shape[1]), axis=2), axis=1) % p)   # int64 diagonal gather is unsupported on the GPU
    class _MXOps:
        """the array operations the device tetrahedra need, mlx flavour"""
        @staticmethod
        def take(tab, idx): return mx.take(tab, mx.array(idx.astype(np.int32)), axis=0)
        @staticmethod
        def where(mask, a, b): return mx.where(mx.array(mask), a, b)
        @staticmethod
        def const(arr): return mx.array(np.ascontiguousarray(arr))
        @staticmethod
        def eval(*a): mx.eval(*a)
    XOPS = _MXOps
elif MJ_BACKEND in ('cupy', 'cupy_sim'):
    if MJ_BACKEND == 'cupy': import cupy as cp
    else: cp = np                                            # numpy standing in for cupy: exercises the same code path
    def dev(a): return a if isinstance(a, cp.ndarray) else cp.asarray(np.ascontiguousarray(a))
    def host(a): return (cp.asnumpy(a) if MJ_BACKEND == 'cupy' else a) if isinstance(a, cp.ndarray) else a
    MJ_CUDA_FP32 = _os.environ.get('MJ_CUDA_FP32', '0') == '1'      # GPUs with slow fp64 (A10G, L4): 8-bit limbs in fp32
    def matmul_dev(p, X, Y):
        """(K,a,b)@(K,b,c) mod p on CUDA: three exact fp64 products on 16-bit limbs (cuBLAS batched dgemm), b <= 2^12;
        with MJ_CUDA_FP32=1 sixteen fp32 products on 8-bit limbs (inner dimension blocked at 256, int32 group sums,
        int64 recombination), for GPUs whose fp64 rate is a small fraction of fp32."""
        if MJ_CUDA_FP32:
            b = X.shape[-1]
            Xl = [((X >> (8 * i)) & 255).astype(cp.float32) for i in range(4)]; Yl = [((Y >> (8 * j)) & 255).astype(cp.float32) for j in range(4)]
            acc = None
            for k0 in range(0, b, 256):
                k1 = min(k0 + 256, b); G = [None] * 7
                for i in range(4):
                    for j in range(4):
                        P = (Xl[i][..., :, k0:k1] @ Yl[j][..., k0:k1, :]).astype(cp.int32); G[i + j] = P if G[i + j] is None else G[i + j] + P
                r = None
                for s_, g in enumerate(G):
                    term = (g.astype(cp.int64) % p) * ((1 << (8 * s_)) % p) % p; r = term if r is None else (r + term) % p
                acc = r if acc is None else (acc + r) % p
            return acc
        Xh = (X >> 16).astype(cp.float64); Xl = (X & 0xFFFF).astype(cp.float64)
        Yh = (Y >> 16).astype(cp.float64); Yl = (Y & 0xFFFF).astype(cp.float64)
        Phh = Xh @ Yh; Pll = Xl @ Yl; Pm = (Xh + Xl) @ (Yh + Yl) - Phh - Pll
        Phh = Phh.astype(cp.int64) % p; Pll = Pll.astype(cp.int64) % p; Pm = Pm.astype(cp.int64) % p
        return (Phh * ((1 << 32) % p) + Pm * 65536 + Pll) % p
    def transpose12(a): return cp.ascontiguousarray(a.transpose(0, 2, 1))
    def trace_dev(R, p): return host(cp.einsum('kii->k', R) % p)
    def eye_dev(K, B): return cp.broadcast_to(cp.eye(B, dtype=cp.int64)[None], (K, B, B))
    class _CPOps:
        @staticmethod
        def take(tab, idx): return tab[cp.asarray(idx)]
        @staticmethod
        def where(mask, a, b): return cp.where(cp.asarray(mask), a, b)
        @staticmethod
        def const(arr): return cp.asarray(np.ascontiguousarray(arr))
        @staticmethod
        def eval(*a): pass
    XOPS = _CPOps
else:
    def dev(a): return a
    def host(a): return a
    def matmul_dev(p, X, Y): return matmul_mod(p, X, Y)
    def transpose12(a): return np.ascontiguousarray(a.transpose(0, 2, 1))
    def trace_dev(R, p): return np.einsum('kii->k', R) % p
    def eye_dev(K, B): return np.broadcast_to(np.eye(B, dtype=np.int64)[None], (K, B, B))
    XOPS = None

def tet_batch_dev(mp, lab, kmax_allowed=6):
    """tet_batch with the table gathers and the modular products on the device (the factorial tables live there for the
    colour); the label arithmetic stays on the host.  Returns host values (T, K) and the ok mask, exactly as tet_batch."""
    p = mp.p; K = mp.K; T = lab.shape[0]
    a, b, e, c, d, f = [lab[:, i] for i in range(6)]
    ai = np.stack([(a + d + e) // 2, (b + c + e) // 2, (a + b + f) // 2, (c + d + f) // 2], axis=1)
    bj = np.stack([(b + d + e + f) // 2, (a + c + e + f) // 2, (a + b + c + d) // 2], axis=1)
    m = ai.max(axis=1); M = bj.min(axis=1); rng = M - m
    adm_ = rng >= 0; ok = adm_ & (rng <= kmax_allowed)
    L = int(max(bj.max() + 2, lab.max() + 1)); L = max(L, getattr(mp, 'qftab_L', 0)); Q, Qi = qfact_tables(mp, L)
    key = ('qftab_dev', L)
    if key not in mp.cache: mp.cache[key] = (dev(Q), dev(Qi))
    Qd, Qid = mp.cache[key]
    g = lambda tab, idx: XOPS.take(tab, np.clip(idx, 0, L))
    I = None
    for j_ in range(3):
        for i_ in range(4):
            v = g(Qd, bj[:, j_] - ai[:, i_]); I = v if I is None else I * v % p
    E = None
    for x in (a, b, c, d, e, f):
        v = g(Qid, x); E = v if E is None else E * v % p
    s = None; kmax = int(max(rng.max(), 0)); zero = XOPS.const(np.zeros((T, K), dtype=np.int64))
    for t_ in range(min(kmax, kmax_allowed) + 1):
        k = m + t_; live = np.repeat((t_ <= rng)[:, None], K, axis=1)
        term = g(Qd, k + 1)
        for i_ in range(4): term = term * g(Qid, k - ai[:, i_]) % p
        for j_ in range(3): term = term * g(Qid, bj[:, j_] - k) % p
        sign = XOPS.const(np.repeat(np.where(k % 2 == 0, 1, p - 1)[:, None], K, axis=1).astype(np.int64))
        term = XOPS.where(live, term * sign % p, zero)
        s = term if s is None else (s + term) % p
    v = I * E % p * s % p; XOPS.eval(v)
    v = host(v); v[~adm_] = 0
    return v, ok

def qfact_tables(mp, L):
    """[x]! and 1/[x]! for x = 0..L as (L+1, K) arrays, EXTENDED rather than rebuilt.

    The table a colour needs runs to 3n+4, three entries longer than the previous colour's, so rebuilding it from
    scratch each time makes the whole run quadratic in the colour for no reason.  Only the new rows are multiplied
    out, and only they are inverted -- inv_vec batches those, so the extension costs one exponentiation however many
    rows it adds."""
    ent = mp.cache.get(('qftab',))
    if ent is not None and ent[0].shape[0] >= L + 1: return ent[0][:L + 1], ent[1][:L + 1]
    have = 0 if ent is None else ent[0].shape[0]
    Q = np.empty((L + 1, mp.K), dtype=np.int64)
    if have: Q[:have] = ent[0]
    else: Q[0] = 1; have = 1
    for x in range(have, L + 1): Q[x] = mp.mul(Q[x - 1], mp.qint(x))
    Qi = np.empty_like(Q)
    if ent is not None: Qi[:ent[1].shape[0]] = ent[1]
    lo = 0 if ent is None else ent[1].shape[0]
    if lo < L + 1: Qi[lo:] = inv_vec(Q[lo:], mp.p)      # inv_vec batches the inversion itself when it pays
    mp.cache[('qftab',)] = (Q, Qi)
    return Q, Qi

def theta_batch(mp, A, B, C):
    """theta(a, b, c) for whole arrays of labels, by gathering the factorial tables.

    Same formula as ModPoints.theta, but the per-tuple Python call and its six cache lookups are replaced by table
    indexing, exactly as tet_batch does for the tetrahedra.  A colour of 8_5 asked for theta four hundred thousand
    times through the scalar path."""
    p = mp.p
    A = np.asarray(A, dtype=np.int64); B = np.asarray(B, dtype=np.int64); C = np.asarray(C, dtype=np.int64)
    m = (A + B - C) // 2; n_ = (B + C - A) // 2; q_ = (A + C - B) // 2
    if (m < 0).any() or (n_ < 0).any() or (q_ < 0).any():        # would index the tables from the wrong end
        raise ValueError("theta_batch called with a non-admissible label triple")
    need = int(max((m + n_ + q_).max() + 1, (m + n_).max(), (n_ + q_).max(), (m + q_).max()))
    Q, Qi = qfact_tables(mp, max(need, getattr(mp, 'qftab_L', 0)))
    v = Q[m + n_ + q_ + 1] * Q[m] % p * Q[n_] % p * Q[q_] % p
    v = v * Qi[m + n_] % p * Qi[n_ + q_] % p * Qi[m + q_] % p
    odd = ((m + n_ + q_) % 2).astype(bool)
    if odd.any(): v[odd] = (p - v[odd]) % p
    return v

def qint_table(mp, L):
    """[k] for k = 0..L as an (L+1, K) array, EXTENDED not rebuilt, and kept under one key.

    Keying this per L retained a whole (2n+2, K) table for every colour of a run -- about 114 MB per worker at the
    8_5 shape, the largest cache component and a quadratic-in-colour leak in the very release that was about
    resource failures.  One growing table, exactly as qfact_tables does."""
    ent = mp.cache.get(('qinttab',))
    if ent is not None and ent.shape[0] >= L + 1: return ent[:L + 1]
    T = np.empty((L + 1, mp.K), dtype=np.int64)
    have = 0
    if ent is not None: T[:ent.shape[0]] = ent; have = ent.shape[0]
    for k in range(have, L + 1): T[k] = mp.qint(k)
    mp.cache[('qinttab',)] = T
    return T

def delta_batch(mp, E):
    """Delta_e = (-1)^e [e+1] for an array of labels."""
    E = np.asarray(E, dtype=np.int64); T = qint_table(mp, int(E.max()) + 1)
    v = T[E + 1].copy(); odd = (E % 2).astype(bool)
    if odd.any(): v[odd] = (mp.p - v[odd]) % mp.p
    return v

def tet_batch(mp, lab, kmax_allowed=6):
    """Kauffman-Lins tetrahedra for a batch of label tuples lab (T, 6) = (a, b, e, c, d, f), vectorised over the tuples
    and the points: each sum runs over k in [max a_i, min b_j]; the tuples used by sixj_rows_fast have short ranges.
    Returns (values (T, K), ok mask): tuples with a longer range than kmax_allowed are left to the scalar routine."""
    p = mp.p; K = mp.K; T = lab.shape[0]
    a, b, e, c, d, f = [lab[:, i] for i in range(6)]
    ai = np.stack([(a + d + e) // 2, (b + c + e) // 2, (a + b + f) // 2, (c + d + f) // 2], axis=1)       # (T, 4)
    bj = np.stack([(b + d + e + f) // 2, (a + c + e + f) // 2, (a + b + c + d) // 2], axis=1)              # (T, 3)
    m = ai.max(axis=1); M = bj.min(axis=1); rng = M - m
    adm_ = rng >= 0; ok = adm_ & (rng <= kmax_allowed)
    L = int(max(bj.max() + 2, lab.max() + 1)); L = max(L, mp.qftab_L) if hasattr(mp, 'qftab_L') else L; Q, Qi = qfact_tables(mp, L)
    def g(tab, idx): return tab[np.clip(idx, 0, L)]
    I = np.ones((T, K), dtype=np.int64)
    for j_ in range(3):
        for i_ in range(4): I = I * g(Q, bj[:, j_] - ai[:, i_]) % p
    E = np.ones((T, K), dtype=np.int64)
    for x in (a, b, c, d, e, f): E = E * g(Qi, x) % p
    s = np.zeros((T, K), dtype=np.int64); kmax = int(max(rng.max(), 0))
    for t_ in range(min(kmax, kmax_allowed) + 1):
        k = m + t_; live = (t_ <= rng)[:, None]
        term = g(Q, k + 1)
        for i_ in range(4): term = term * g(Qi, k - ai[:, i_]) % p
        for j_ in range(3): term = term * g(Qi, bj[:, j_] - k) % p
        sign = np.where(k % 2 == 0, 1, p - 1)[:, None]
        s = (s + np.where(live, term * sign % p, 0)) % p
    v = I * E % p * s % p
    v[~adm_] = 0
    return v, ok

def sixj_rows_fast(mp, n, j):
    """sixj_rows with the row coefficients computed for all rows at once: the reference entries U[c, e] at the three
    lowest columns and the verification column have tetrahedral sums of at most a few terms, so they are batched
    (tet_batch), the 3x3 Cramer solves are vectorised over the rows and the two modular inversions per row become two
    batched inversions per table; only the row recurrence itself is sequential.  Falls back to sixj_rows row by row
    where a determinant vanishes or the verification fails (exactly as before)."""
    p = mp.p; K = mp.K
    cs = [c for c in range(0, 2 * n + 1, 2) if adm(c, n, j)]
    es = [e for e in range(0, 2 * n + 1, 2) if adm(n, e, j)]
    B, Bp = len(cs), len(es)
    if B <= 2 or Bp < 4: return sixj_rows(mp, n, j)
    sel = (0, 1, 2); ver = Bp - 1; cols = list(sel) + [ver]
    # reference entries: (rows x 4 columns) tetrahedra in one batch; first two rows fully
    lab = np.array([(n, j, c, n, n, es[b]) for c in cs for b in cols] + [(n, j, cs[a], n, n, e) for a in (0, 1) for e in es], dtype=np.int64)
    vals, ok = (tet_batch_dev if MJ_TET == 'dev' and XOPS is not None else tet_batch)(mp, lab)
    if not ok.all():
        for t_ in np.nonzero(~ok)[0]: vals[t_] = mp.tet(*[int(x) for x in lab[t_]])
    # recouple = tet * Delta_e / (theta(n,n,e) theta(n,j,e)): per-column factors, one batched inversion
    th = np.stack([mp.mul(mp.theta(n, n, e), mp.theta(n, j, e)) for e in es])                                # (Bp, K)
    De = np.stack([mp.Delta(e) for e in es])
    x = np.stack([mp.add(mp.apow(2 * e + 2), mp.apow(-2 * e - 2)) for e in es])                              # (Bp, K)
    # the recurrence coefficients are invariant under the per-column scaling U[c, e] -> U[c, e] * colf[e] (it acts on
    # every row alike), so Cramer runs on the unscaled tetrahedra and the scaling is applied afterwards
    ref = vals[:B * 4].reshape(B, 4, K)
    A1 = ref[2:, :3]; B1 = ref[1:-1, :3]; G1 = ref[:-2, :3]; R1 = x[list(sel)][None] * B1 % p               # (B-2, 3, K)
    def det3m(m0, m1, m2):   # columns of the 3x3 systems as (B-2, 3, K): rows i give (m0[i], m1[i], m2[i])
        t1 = m0[:, 0] * ((m1[:, 1] * m2[:, 2] - m1[:, 2] * m2[:, 1]) % p) % p
        t2 = m0[:, 1] * ((m1[:, 0] * m2[:, 2] - m1[:, 2] * m2[:, 0]) % p) % p
        t3 = m0[:, 2] * ((m1[:, 0] * m2[:, 1] - m1[:, 1] * m2[:, 0]) % p) % p
        return (t1 - t2 + t3) % p
    D = det3m(A1, B1, G1); Da = det3m(R1, B1, G1); Db = det3m(A1, R1, G1); Dg = det3m(A1, B1, R1)
    bad_rows = ((D == 0) | (Da == 0)).any(axis=1)
    # one batched inversion for the column factors, the determinants and the leading coefficients (Da/D inverted as D/Da)
    inv_all = inv_vec(np.concatenate([th, np.where(D == 0, 1, D), np.where(Da == 0, 1, Da)]), p)
    thi = inv_all[:Bp]; Dinv = inv_all[Bp:Bp + B - 2]; Dainv = inv_all[Bp + B - 2:]
    colf = De * thi % p; ref = ref * colf[cols][None] % p                                                    # U[c, cols]
    U = np.zeros((B, Bp, K), dtype=np.int64)
    U[0] = vals[B * 4:B * 4 + Bp] * colf % p; U[1] = vals[B * 4 + Bp:] * colf % p
    ca = Da * Dinv % p; cb = Db * Dinv % p; cg = Dg * Dinv % p; cainv = D * Dainv % p
    direct = lambda c, e: mp.recouple(n, n, c, n, j, e)
    for a in range(2, B):
        i = a - 2
        if bad_rows[i]:
            FALLBACKS[0] += 1
            for b, e in enumerate(es): U[a, b] = direct(cs[a], e)
            continue
        row = (x * U[a - 1] - cb[i][None, :] * U[a - 1]) % p
        row = (row - cg[i][None, :] * U[a - 2]) % p
        row = row * cainv[i][None, :] % p
        if not np.array_equal(row[ver], ref[a, 3]):
            FALLBACKS[0] += 1
            for b, e in enumerate(es): U[a, b] = direct(cs[a], e)
            continue
        U[a] = row
    return cs, es, U

SIXJ_ENTRY_BUDGET = int(float(_os.environ.get('MJ_TABLE_ENTRIES', '2e7')))   # int64 entries of 6j tables held per group

def sixj_tables_batch(mp, n, js, tuple_budget=24000):
    """All 6j tables of a colour into mp.sixj_cache (tests and small colours); see sixj_table_groups."""
    mp.sixj_cache = {}
    for group in sixj_table_groups(mp, n, js, tuple_budget, entry_budget=None):
        for j, cs, es, U in group: mp.sixj_cache[j] = (cs, es, U)

def sixj_table_groups(mp, n, js, tuple_budget=24000, entry_budget=SIXJ_ENTRY_BUDGET):
    """The 6j tables {n n c; n j e} of a colour for the labels js, yielded in groups of (j, cs, es, U): within a group the
    tetrahedra and the inversions are batched across tables (up to tuple_budget tetrahedra and entry_budget table
    entries, which bounds the memory), the row recurrences stay per table.  Exactly sixj_rows's output per table."""
    p = mp.p; K = mp.K
    specs = []
    for j in js:
        cs = [c for c in range(0, 2 * n + 1, 2) if adm(c, n, j)]; es = [e for e in range(0, 2 * n + 1, 2) if adm(n, e, j)]
        if len(cs) <= 2 or len(es) < 4: yield [(j,) + tuple(sixj_rows(mp, n, j))]; continue
        specs.append((j, cs, es))
    i = 0
    while i < len(specs):
        batch, count, ents = [], 0, 0
        while i < len(specs) and (not batch or (count + 4 * len(specs[i][1]) + 2 * len(specs[i][2]) <= tuple_budget and
                                                (entry_budget is None or ents + len(specs[i][1]) * len(specs[i][2]) * K <= entry_budget))):
            batch.append(specs[i]); count += 4 * len(specs[i][1]) + 2 * len(specs[i][2]); ents += len(specs[i][1]) * len(specs[i][2]) * K; i += 1
        labs, offs = [], []
        for j, cs, es in batch:
            sel = (0, 1, 2); ver = len(es) - 1; cols = list(sel) + [ver]
            offs.append(len(labs))
            labs += [(n, j, c, n, n, es[b]) for c in cs for b in cols] + [(n, j, cs[a], n, n, e) for a in (0, 1) for e in es]
        lab = np.array(labs, dtype=np.int64); vals, ok = (tet_batch_dev if MJ_TET == 'dev' and XOPS is not None else tet_batch)(mp, lab)
        for t_ in np.nonzero(~ok)[0]: vals[t_] = mp.tet(*[int(x) for x in lab[t_]])
        # per table: reference entries, Cramer determinants; gather everything to invert
        per = []; to_inv = []
        for (j, cs, es), off in zip(batch, offs):
            B, Bp = len(cs), len(es); sel = (0, 1, 2); ver = Bp - 1; cols = list(sel) + [ver]
            ea = np.array(es, dtype=np.int64)
            th = theta_batch(mp, n, n, ea) * theta_batch(mp, n, j, ea) % p; De = delta_batch(mp, ea)
            x = np.stack([mp.add(mp.apow(2 * e + 2), mp.apow(-2 * e - 2)) for e in es])
            ref = vals[off:off + B * 4].reshape(B, 4, K); rows01 = vals[off + B * 4:off + B * 4 + 2 * Bp].reshape(2, Bp, K)
            A1 = ref[2:, :3]; B1 = ref[1:-1, :3]; G1 = ref[:-2, :3]; R1 = x[list(sel)][None] * B1 % p
            def det3m(m0, m1, m2):
                t1 = m0[:, 0] * ((m1[:, 1] * m2[:, 2] - m1[:, 2] * m2[:, 1]) % p) % p
                t2 = m0[:, 1] * ((m1[:, 0] * m2[:, 2] - m1[:, 2] * m2[:, 0]) % p) % p
                t3 = m0[:, 2] * ((m1[:, 0] * m2[:, 1] - m1[:, 1] * m2[:, 0]) % p) % p
                return (t1 - t2 + t3) % p
            D = det3m(A1, B1, G1); Da = det3m(R1, B1, G1); Db = det3m(A1, R1, G1); Dg = det3m(A1, B1, R1)
            per.append((j, cs, es, th, De, x, ref, rows01, D, Da, Db, Dg, cols, ver))
            to_inv += [th, np.where(D == 0, 1, D), np.where(Da == 0, 1, Da)]
        inv_all = inv_vec(np.concatenate(to_inv), p); pos = 0; done = []
        for (j, cs, es, th, De, x, ref, rows01, D, Da, Db, Dg, cols, ver) in per:
            B, Bp = len(cs), len(es)
            thi = inv_all[pos:pos + Bp]; Dinv = inv_all[pos + Bp:pos + Bp + B - 2]; Dainv = inv_all[pos + Bp + B - 2:pos + Bp + 2 * (B - 2)]; pos += Bp + 2 * (B - 2)
            colf = De * thi % p; ref = ref * colf[cols][None] % p
            U = np.zeros((B, Bp, K), dtype=np.int64); U[0] = rows01[0] * colf % p; U[1] = rows01[1] * colf % p
            bad_rows = ((D == 0) | (Da == 0)).any(axis=1)
            ca = Da * Dinv % p; cb = Db * Dinv % p; cg = Dg * Dinv % p; cainv = D * Dainv % p
            direct = lambda c, e: mp.recouple(n, n, c, n, j, e)
            for a in range(2, B):
                i_ = a - 2
                if bad_rows[i_]:
                    FALLBACKS[0] += 1
                    for b, e in enumerate(es): U[a, b] = direct(cs[a], e)
                    continue
                row = (x * U[a - 1] - cb[i_][None, :] * U[a - 1]) % p
                row = (row - cg[i_][None, :] * U[a - 2]) % p
                row = row * cainv[i_][None, :] % p
                if not np.array_equal(row[ver], ref[a, 3]):
                    FALLBACKS[0] += 1
                    for b, e in enumerate(es): U[a, b] = direct(cs[a], e)
                    continue
                U[a] = row
            done.append((j, cs, es, U))
        yield done

# ----------------------------------------------------------------------------------------------
# general plat closure: 2b strands, left-comb fusion basis (((1 2) 3) 4) ... 2b with internal labels c_1..c_{2b-2}, c_0 = n
# (strand 1), c_{2b-2} = n (total 0).  sigma_1 is the twist on c_1; sigma_k (k >= 2) acts on c_{k-1} inside the block
# (c_{k-2}, c_k) through the 6j family F[y, e] = {x n y; n z e} (x = c_{k-2}, z = c_k, e the label of strands k, k+1):
#     rho(sigma_k)[y, y'] = sum_e F[y, e] tw(e) F[y', e] theta(x,e,z) theta(n,n,e) Delta_y' / (Delta_e theta(x,n,y') theta(y',n,z))
# and sigma_{2b-1} is the twist on e = c_{2b-3} (c_{2b-2} = n forces e = c_{2b-3}).  The cups (2i-1, 2i) -> 0 are the single
# basis state c_odd = 0, c_even = n, and the closure is Delta_n^b times the (cup, cup) matrix element (the b = 2 case is
# plat_closure_fast).  Vector propagation only: the state is a dense tensor over the free labels c_1..c_{2b-3}.
def sixj_families_batch(mp, pairs, n, tuple_budget=24000):
    """{(x, z): (ys, es, F)} for many neighbour-label pairs at once: the reference tetrahedra of every family in one
    batch, the column and Cramer inversions of a group in one batched inversion, only the row recurrences per family.
    Identical output to sixj_family pair by pair."""
    p = mp.p; K = mp.K; out = {}; specs = []
    for (x, z) in pairs:
        if (x, z) in out or (x, z) in [(s[0], s[1]) for s in specs]: continue
        ys = [y for y in range((x + n) % 2, min(x, z) + n + 1, 2) if adm(x, n, y) and adm(y, n, z)]
        es = [e for e in range(0, min(2 * n, x + z) + 1, 2) if adm(n, n, e) and adm(x, e, z)]
        if len(ys) <= 2 or len(es) < 4: out[(x, z)] = sixj_family(mp, x, z, n); continue
        specs.append((x, z, ys, es))
    i = 0
    while i < len(specs):
        batch, count = [], 0
        while i < len(specs) and (not batch or count + 4 * len(specs[i][2]) + 2 * len(specs[i][3]) <= tuple_budget):
            batch.append(specs[i]); count += 4 * len(specs[i][2]) + 2 * len(specs[i][3]); i += 1
        labs, offs = [], []
        for (x, z, ys, es) in batch:
            cols = [0, 1, 2, len(es) - 1]; offs.append(len(labs))
            labs += [(x, z, y, n, n, es[b]) for y in ys for b in cols] + [(x, z, ys[a], n, n, e) for a in (0, 1) for e in es]
        lab = np.array(labs, dtype=np.int64)
        vals, ok = (tet_batch_dev if MJ_TET == 'dev' and XOPS is not None else tet_batch)(mp, lab)
        for t_ in np.nonzero(~ok)[0]: vals[t_] = mp.tet(*[int(v) for v in lab[t_]])
        per, to_inv = [], []
        for (x, z, ys, es), off in zip(batch, offs):
            B, Bp = len(ys), len(es); sel = (0, 1, 2); ver = Bp - 1; cols = list(sel) + [ver]
            th = np.stack([mp.mul(mp.theta(x, z, e), mp.theta(n, n, e)) for e in es]); De = np.stack([mp.Delta(e) for e in es])
            xv = np.stack([mp.add(mp.apow(2 * e + 2), mp.apow(-2 * e - 2)) for e in es])
            ref = vals[off:off + B * 4].reshape(B, 4, K); rows01 = vals[off + B * 4:off + B * 4 + 2 * Bp].reshape(2, Bp, K)
            A1 = ref[2:, :3]; B1 = ref[1:-1, :3]; G1 = ref[:-2, :3]; R1 = xv[list(sel)][None] * B1 % p
            def det3m(m0, m1, m2):
                t1 = m0[:, 0] * ((m1[:, 1] * m2[:, 2] - m1[:, 2] * m2[:, 1]) % p) % p
                t2 = m0[:, 1] * ((m1[:, 0] * m2[:, 2] - m1[:, 2] * m2[:, 0]) % p) % p
                t3 = m0[:, 2] * ((m1[:, 0] * m2[:, 1] - m1[:, 1] * m2[:, 0]) % p) % p
                return (t1 - t2 + t3) % p
            D = det3m(A1, B1, G1); Da = det3m(R1, B1, G1); Db = det3m(A1, R1, G1); Dg = det3m(A1, B1, R1)
            per.append((x, z, ys, es, De, xv, ref, rows01, D, Da, Db, Dg, cols, ver))
            to_inv += [th, np.where(D == 0, 1, D), np.where(Da == 0, 1, Da)]
        inv_all = inv_vec(np.concatenate(to_inv), p); pos = 0
        for (x, z, ys, es, De, xv, ref, rows01, D, Da, Db, Dg, cols, ver) in per:
            B, Bp = len(ys), len(es)
            thi = inv_all[pos:pos + Bp]; Dinv = inv_all[pos + Bp:pos + Bp + B - 2]; Dainv = inv_all[pos + Bp + B - 2:pos + Bp + 2 * (B - 2)]
            pos += Bp + 2 * (B - 2)
            colf = De * thi % p; refs = ref * colf[cols][None] % p
            F = np.zeros((B, Bp, K), dtype=np.int64); F[0] = rows01[0] * colf % p; F[1] = rows01[1] * colf % p
            bad = ((D == 0) | (Da == 0)).any(axis=1)
            ca = Da * Dinv % p; cb = Db * Dinv % p; cg = Dg * Dinv % p; cainv = D * Dainv % p
            direct = lambda y, e: mp.recouple(x, n, y, n, z, e)
            for a in range(2, B):
                i_ = a - 2
                if bad[i_]:
                    FALLBACKS[0] += 1
                    for b, e in enumerate(es): F[a, b] = direct(ys[a], e)
                    continue
                row = (xv * F[a - 1] - cb[i_][None, :] * F[a - 1]) % p
                row = (row - cg[i_][None, :] * F[a - 2]) % p
                row = row * cainv[i_][None, :] % p
                if not np.array_equal(row[ver], refs[a, 3]):
                    FALLBACKS[0] += 1
                    for b, e in enumerate(es): F[a, b] = direct(ys[a], e)
                    continue
                F[a] = row
            out[(x, z)] = (ys, es, F)
    return out

def generator_blocks_batch(mp, pairs, n, sign, direct=False):
    """{(x, z): (ys, R)} for many neighbour-label pairs at once, with the families and the theta / Delta inversions
    batched.  Identical output to generator_block pair by pair.  direct: the 6j families entry by entry
    (sixj_families_direct) instead of by the row recurrence; the same values."""
    p = mp.p; fams = (sixj_families_direct if direct else sixj_families_batch)(mp, pairs, n); to_inv = []; per = []
    for (x, z) in fams:
        ys, es, F = fams[(x, z)]
        if not ys or not es: per.append((x, z, ys, es, F, None, None)); continue
        De = np.stack([mp.Delta(e) for e in es]); TH = np.stack([mp.mul(mp.theta(x, n, y), mp.theta(y, n, z)) for y in ys])
        per.append((x, z, ys, es, F, len(to_inv), len(De))); to_inv += [De, TH]
    inv_all = inv_vec(np.concatenate(to_inv), p) if to_inv else None
    off = 0; pos = {}
    for k, arr in enumerate(to_inv): pos[k] = off; off += arr.shape[0]
    out = {}
    for (x, z, ys, es, F, k0, nDe) in per:
        if k0 is None: out[(x, z)] = (ys, None); continue
        DeI = inv_all[pos[k0]:pos[k0] + nDe]; THI = inv_all[pos[k0 + 1]:pos[k0 + 1] + len(ys)]
        tw = np.stack([mp.twist(n, n, e, sign) for e in es])
        wE = np.stack([mp.mul(mp.theta(x, e, z), mp.theta(n, n, e)) for e in es]) * DeI % p
        Dy = np.stack([mp.Delta(y) for y in ys]) * THI % p
        Ft = np.ascontiguousarray(F.transpose(2, 0, 1))
        M = matmul_dev(p, dev((Ft * (tw * wE % p).T[:, None, :]) % p), transpose12(dev(Ft)))
        out[(x, z)] = (ys, (M * dev(Dy.T)[:, None, :]) % p)
    return out

def sixj_family(mp, x, z, n):
    """F[y, e] = recouple(x, n, y, n, z, e) for y in adm(x, n) & adm(n, z), e in adm(n, n) & adm(x, z), as (B_y, B_e, K);
    rows by the three-term recurrence in y (coefficients from the three lowest e columns, verified at the highest),
    exactly as sixj_rows_fast, which is the case x = n.  Returns (ys, es, F)."""
    p = mp.p; K = mp.K
    ys = [y for y in range((x + n) % 2, min(x, z) + n + 1, 2) if adm(x, n, y) and adm(y, n, z)]
    es = [e for e in range(0, min(2 * n, x + z) + 1, 2) if adm(n, n, e) and adm(x, e, z)]
    B, Bp = len(ys), len(es)
    if B == 0 or Bp == 0: return ys, es, np.zeros((B, Bp, K), dtype=np.int64)
    direct = lambda y, e: mp.recouple(x, n, y, n, z, e)
    if B <= 2 or Bp < 4:
        F = np.zeros((B, Bp, K), dtype=np.int64)
        for a, y in enumerate(ys):
            for b, e in enumerate(es): F[a, b] = direct(y, e)
        return ys, es, F
    sel = (0, 1, 2); ver = Bp - 1; cols = list(sel) + [ver]
    # tet(x, z, y, n, n, e) = the tetrahedron behind recouple(x, n, y, n, z, e); column factors Delta_e / (theta(x,z,e) theta(n,n,e))
    lab = np.array([(x, z, y, n, n, es[b]) for y in ys for b in cols] + [(x, z, ys[a], n, n, e) for a in (0, 1) for e in es], dtype=np.int64)
    vals, ok = (tet_batch_dev if MJ_TET == 'dev' and XOPS is not None else tet_batch)(mp, lab)
    for t_ in np.nonzero(~ok)[0]: vals[t_] = mp.tet(*[int(v) for v in lab[t_]])
    th = np.stack([mp.mul(mp.theta(x, z, e), mp.theta(n, n, e)) for e in es]); De = np.stack([mp.Delta(e) for e in es])
    xv = np.stack([mp.add(mp.apow(2 * e + 2), mp.apow(-2 * e - 2)) for e in es])
    ref = vals[:B * 4].reshape(B, 4, K); rows01 = vals[B * 4:].reshape(2, Bp, K)
    A1 = ref[2:, :3]; B1 = ref[1:-1, :3]; G1 = ref[:-2, :3]; R1 = xv[list(sel)][None] * B1 % p
    def det3m(m0, m1, m2):
        t1 = m0[:, 0] * ((m1[:, 1] * m2[:, 2] - m1[:, 2] * m2[:, 1]) % p) % p
        t2 = m0[:, 1] * ((m1[:, 0] * m2[:, 2] - m1[:, 2] * m2[:, 0]) % p) % p
        t3 = m0[:, 2] * ((m1[:, 0] * m2[:, 1] - m1[:, 1] * m2[:, 0]) % p) % p
        return (t1 - t2 + t3) % p
    D = det3m(A1, B1, G1); Da = det3m(R1, B1, G1); Db = det3m(A1, R1, G1); Dg = det3m(A1, B1, R1)
    inv_all = inv_vec(np.concatenate([th, np.where(D == 0, 1, D), np.where(Da == 0, 1, Da)]), p)
    thi = inv_all[:Bp]; Dinv = inv_all[Bp:Bp + B - 2]; Dainv = inv_all[Bp + B - 2:]
    colf = De * thi % p; ref = ref * colf[cols][None] % p
    F = np.zeros((B, Bp, K), dtype=np.int64); F[0] = rows01[0] * colf % p; F[1] = rows01[1] * colf % p
    bad_rows = ((D == 0) | (Da == 0)).any(axis=1)
    ca = Da * Dinv % p; cb = Db * Dinv % p; cg = Dg * Dinv % p; cainv = D * Dainv % p
    for a in range(2, B):
        i = a - 2
        if bad_rows[i]:
            FALLBACKS[0] += 1
            for b, e in enumerate(es): F[a, b] = direct(ys[a], e)
            continue
        row = (xv * F[a - 1] - cb[i][None, :] * F[a - 1]) % p
        row = (row - cg[i][None, :] * F[a - 2]) % p
        row = row * cainv[i][None, :] % p
        if not np.array_equal(row[ver], ref[a, 3]):
            FALLBACKS[0] += 1
            for b, e in enumerate(es): F[a, b] = direct(ys[a], e)
            continue
        F[a] = row
    return ys, es, F

def generator_block(mp, x, z, n, sign):
    """rho(sigma) on the label y between x and z (both n-strands crossing): (ys, R (K, B_y, B_y)) in the left-comb basis."""
    p = mp.p; ys, es, F = sixj_family(mp, x, z, n)
    B, Bp = len(ys), len(es)
    if B == 0: return ys, None
    tw = np.stack([mp.twist(n, n, e, sign) for e in es])                                                    # (Bp, K)
    wE = np.stack([mp.mul(mp.theta(x, e, z), mp.theta(n, n, e)) for e in es]); DeI = inv_vec(np.stack([mp.Delta(e) for e in es]), p)
    wE = wE * DeI % p                                                                                        # theta theta / Delta_e
    Dy = np.stack([mp.Delta(y) for y in ys]); thy = inv_vec(np.stack([mp.mul(mp.theta(x, n, y), mp.theta(y, n, z)) for y in ys]), p)
    Dy = Dy * thy % p                                                                                        # Delta_y / (theta theta)
    Ft = np.ascontiguousarray(F.transpose(2, 0, 1))                                                          # (K, B, Bp)
    M = matmul_dev(p, dev((Ft * (tw * wE % p).T[:, None, :]) % p), transpose12(dev(Ft)))                     # sum_e F[y,e] tw wE F[y',e]
    R = (M * dev(Dy.T)[:, None, :]) % p                                                                      # (K, B, B), columns scaled by Dy'
    return ys, R

def comb_axes(n, L):
    """Admissible labels of the left-comb fusion basis of L = 2b strands of colour n: c_k = fusion of strands 1..k+1,
    so c_0 = n, c_{L-2} = n and c_{L-1} = 0 are fixed and c_1 .. c_{L-3} are free.  Parity alternates: c_k is even for k
    odd and congruent to n for k even; |c_k| <= min((k+1) n, (L-1-k) n).  Returns the label list of each free axis."""
    out = []
    for k in range(1, L - 2):
        par = 0 if k % 2 else n % 2
        hi = min((k + 1) * n, (L - 1 - k) * n)
        out.append(list(range(par, hi + 1, 2)))
    return out

def cup_plan(matching, L):
    """Peel the adjacent cups of a non-crossing matching of 1..L (set of frozensets), innermost first.  Each peel of a
    cup at reduced positions (i, i+1) frees the label before it and forces the label after it back to the one before
    that: returns [(free label index, source label index, forced label index)] in original comb indices, with -1
    standing for the vacuum c_{-1} = 0."""
    pos = list(range(1, L + 1)); plan = []
    m = {frozenset(p) for p in matching}
    while pos:
        for j in range(len(pos) - 1):
            if frozenset((pos[j], pos[j + 1])) in m: break
        else: raise ValueError("matching is not non-crossing: %s" % sorted(tuple(sorted(x)) for x in m))
        src = pos[j - 1] - 1 if j >= 1 else -1
        plan.append((pos[j] - 1, src, pos[j + 1] - 1))
        del pos[j:j + 2]
    return plan

def _label_values(k, n, L, axes):
    """Labels the comb index k can take: fixed at the ends, the free axis otherwise."""
    if k == -1 or k == L - 1: return [0], None
    if k == 0 or k == L - 2: return [n], None
    return axes[k - 1], k - 1

def _place(M, axpos, nfree):
    """Broadcast a factor whose leading axes are the free axes in axpos (None = that operand is fixed, size 1) and whose
    last axis is the point axis (or 1) over the state tensor."""
    shape = [1] * (nfree + 1); shape[-1] = M.shape[-1]
    for d, a in enumerate(axpos):
        if a is not None: shape[a] = M.shape[d]
    return M.reshape(shape)

def cup_amplitudes(mp, n, x, ys):
    """A(x, y): the comb-basis components of the state in which two colour-n strands inserted after a label x fuse to 0.
    That state is the e = 0 vector of the fusion basis, so its comb components are the INVERSE recoupling direction --
    the e = 0 column of the 6j family with the same theta / Delta weights that BraidRep.sigma2 uses to come back from
    the e basis (weights w_e for the column, Delta_y / (theta theta) for the row)."""
    p = mp.p; fys, es, F = sixj_family(mp, x, x, n)
    out = np.zeros((len(ys), mp.K), dtype=np.int64)
    if 0 not in es: return out
    i0 = es.index(0)
    w0 = mp.mul(mp.mul(mp.theta(x, 0, x), mp.theta(n, n, 0)), mp.Delta_inv(0))
    pos = {y: a for a, y in enumerate(fys)}
    for b, y in enumerate(ys):
        if y not in pos: continue
        Dy = mp.mul(mp.Delta(y), mp.inv(mp.mul(mp.theta(x, n, y), mp.theta(y, n, x))))
        out[b] = mp.mul(mp.mul(F[pos[y], i0], w0), Dy)
    return out

def cup_state(mp, n, L, matching, axes):
    """|P> in the left-comb basis as a dense tensor over the free axes (shape (nl_1, ..., nl_{L-3}, K))."""
    p = mp.p; K = mp.K; nfree = L - 3
    T = np.ones(tuple(len(a) for a in axes) + (K,), dtype=np.int64)
    for f, s, d in cup_plan(matching, L):
        sv, sa = _label_values(s, n, L, axes); fv, fa = _label_values(f, n, L, axes); dv, da = _label_values(d, n, L, axes)
        A = np.stack([cup_amplitudes(mp, n, x, fv) for x in sv])                      # (|s|, |f|, K)
        T = T * _place(A, [sa, fa], nfree) % p
        D = np.array([[1 if a == b else 0 for b in dv] for a in sv], dtype=np.int64)  # delta(c_d, c_s)
        T = T * _place(D[:, :, None], [sa, da], nfree) % p
    return T

def comb_metric(mp, n, L, axes):
    """The Kauffman-Lins norm of the comb basis: <c|c> = Delta_n * prod_k theta(c_{k-1}, n, c_k) / Delta_{c_k}, with
    c_0 = c_{L-2} = n.  On the standard cup state this is Delta_n^b, the factor plat_closure_fast applies by hand."""
    p = mp.p; nfree = L - 3
    G = np.ones(tuple(len(a) for a in axes) + (mp.K,), dtype=np.int64) * mp.Delta(n)[None] % p
    for k in range(1, L - 1):
        pv, pa = _label_values(k - 1, n, L, axes); cv, ca = _label_values(k, n, L, axes)
        M = np.stack([np.stack([mp.mul(mp.theta(x, n, y), mp.Delta_inv(y)) if adm(x, n, y) else np.zeros(mp.K, dtype=np.int64) for y in cv]) for x in pv])
        G = G * _place(M, [pa, ca], nfree) % p
    return G

def plat_closure_general(mp, word, b, n, bottom=None, top=None):
    """<caps| rho(word) |cups> for a 2b-strand braid word (letters +-k, 1 <= k <= 2b-1) with colour-n strands and
    arbitrary non-crossing cup / cap pairings (default: the adjacent pattern (1,2)(3,4)...).  Vector propagation in the
    left-comb fusion basis: sigma_1 and sigma_{2b-1} are diagonal, sigma_k acts on the label c_{k-1} inside the block
    (c_{k-2}, c_k) through the general 6j family.

    b = 1 (two strands, one cup, one cap: the unknot, with a kink per letter +-1) has no free comb label, so it is
    evaluated directly: the cup state is the vacuum c_1 = 0, sigma_1^{+-1} acts on it by the twist of (n, n; 0), and
    the metric is Delta_n.  The empty word gives Delta_n."""
    p = mp.p; K = mp.K; L = 2 * b; nfree = L - 3
    if b == 1:
        for pr in (bottom, top):
            if pr is not None and sorted(tuple(sorted(x)) for x in pr) != [(1, 2)]:
                raise ValueError("a 2-strand plat has the one pairing (1, 2): %s" % (pr,))
        v = mp.Delta(n) % p
        for letter in word:
            if abs(letter) != 1: raise ValueError("letter %d outside 1..1 on 2 strands" % letter)
            v = mp.mul(v, mp.twist(n, n, 0, 1 if letter > 0 else -1))
        return v
    std = [(2 * i + 1, 2 * i + 2) for i in range(b)]
    axes = comb_axes(n, L); idx = [{c: a for a, c in enumerate(ax)} for ax in axes]
    V = cup_state(mp, n, L, bottom or std, axes)
    cache = {}
    for letter in word:
        k = abs(letter); s = 1 if letter > 0 else -1
        if k == 1:                                        # strands 1, 2: diagonal on c_1
            tw = np.stack([mp.twist(n, n, c, s) for c in axes[0]])
            V = V * tw.reshape((-1,) + (1,) * (nfree - 1) + (K,)) % p; continue
        xv, xa = _label_values(k - 2, n, L, axes); yv, ya = _label_values(k - 1, n, L, axes); zv, za = _label_values(k, n, L, axes)
        Vn = np.zeros_like(V)
        need = [(x, z) for x in xv for z in zv if (x, z, s) not in cache]
        if need:
            for (x, z), v in generator_blocks_batch(mp, need, n, s).items(): cache[(x, z, s)] = v
        for x in xv:
            for z in zv:
                ys, R = cache[(x, z, s)]
                if R is None or not ys: continue
                sl = [slice(None)] * (nfree + 1)
                if xa is not None: sl[xa] = idx[xa][x]
                if za is not None: sl[za] = idx[za][z]
                if ya is None:                             # y fixed (k = L-1): the block is 1x1, a diagonal factor
                    Vn[tuple(sl)] = (V[tuple(sl)] * R[:, 0, 0].reshape((1,) * (V[tuple(sl)].ndim - 1) + (K,))) % p; continue
                # ys.index inside this loop is a linear scan per kept label, inside a loop over (x, z) pairs, inside
                # a loop over braid letters -- one dict built once replaces all of it
                ypos = {y: t for t, y in enumerate(ys)}
                keep = [y for y in ys if y in idx[ya]]
                if not keep: continue
                sl[ya] = [idx[ya][y] for y in keep]; rows = [ypos[y] for y in keep]
                sub = V[tuple(sl)]                                              # y axis kept, x/z axes dropped
                q = ya - sum(1 for a in (xa, za) if a is not None and a < ya)    # position of the y axis in sub
                W = np.moveaxis(np.moveaxis(sub, sub.ndim - 1, 0), q + 1, 1)     # (K, B, rest...)
                rest = W.shape[2:]; W = np.ascontiguousarray(W.reshape(K, len(keep), -1))
                Rt = np.ascontiguousarray(host(R)[:, rows][:, :, rows].transpose(0, 2, 1))   # row-vector convention
                out = host(matmul_dev(p, dev(Rt), dev(W))).reshape((K, len(keep)) + rest)
                Vn[tuple(sl)] = np.moveaxis(np.moveaxis(out, 1, q + 1), 0, -1)
        V = Vn
    Q = cup_state(mp, n, L, top or std, axes); G = comb_metric(mp, n, L, axes)
    return (Q * G % p * V % p).reshape(-1, K).sum(axis=0) % p

# ----------------------------------------------------------------------------------------------
# The sparse plat engine.  plat_closure_general stores the state as a dense tensor over the full product of the comb
# label ranges; on 2b strands only a fraction of those label sequences is admissible (at n = 10: about 1/3, 1/12,
# 1/74, 1/642 of them for b = 3, 4, 5, 6).  plat_closure_sparse runs the same closure on the admissible sequences
# only: a state is an (ns, K) array of values on the rows of S, the (ns, L-3) array of admissible free labels
# c_1 .. c_{L-3}.  A letter +-k acts on the column of c_{k-1}: the states are grouped by the pair of neighbours
# (c_{k-2}, c_k) and, inside a group, by all their other labels, and each group is one batched product with the
# generator block of generator_blocks_batch.  The cup and cap vectors are products of cup amplitudes along the peel
# plan of the pairing (cup_plan), and the metric is the Kauffman-Lins norm of each sequence (comb_metric).  The sum
# over the sequences of cap vector x metric x state is the closure, the same number as plat_closure_general.
#
# direct = True computes every 6j entry {x n y; n z e} of a family from its tetrahedron (sixj_families_direct) instead
# of by the three-term row recurrence, and acts by sigma_1 through the generator block of the vacuum pair (0, c_1)
# instead of the twist: every letter by its generator block from directly computed 6j entries, and the cup amplitudes
# by direct recoupling, the form in which the plat engine is to be mirrored in Lean (no recurrence to prove).  The values
# are the same field elements either way; the switch is MJ_PLAT_SIXJ=direct, or the argument.

PLAT_SIXJ = _os.environ.get('MJ_PLAT_SIXJ', 'fast').lower()                 # 'fast' (recurrence) or 'direct'
PLAT_ENGINE = _os.environ.get('MJ_PLAT_ENGINE', 'auto').lower()             # 'auto', 'dense' or 'sparse'
PLAT_STATE_ENTRIES = int(float(_os.environ.get('MJ_PLAT_ENTRIES', '4e7')))  # int64 entries of a sparse state per batch
PLAT_DENSE_STATES = int(float(_os.environ.get('MJ_PLAT_DENSE', '4096')))     # dense label tensor size above which
                                                                            # 'auto' takes the sparse engine at b = 2
# The engine mirror (--engine-mirror, and --certify): every plat closure -- the 4-plat route 'plat' as well, which
# otherwise runs plat_closure_fast (the BraidRep recurrence engine), the 'plat2b' route and nested Markov closures --
# on plat_closure_sparse with the direct 6j families, the algorithm Lean's EngineP.jones writes out
# (Engine/Plat/Algorithm.lean).  The 3-strand Markov engine is already the mirror of Lean's Engine.jones.
ENGINE_MIRROR = _os.environ.get('MJ_ENGINE_MIRROR', '').lower() in ('1', 'true', 'yes')

def sixj_families_direct(mp, pairs, n, tuple_budget=200000):
    """{(x, z): (ys, es, F)} with F[y, e] = recouple(x, n, y, n, z, e) = Tet[x z y; n n e] Delta_e / (theta(x, z, e)
    theta(n, n, e)) computed entry by entry: every tetrahedron of a group of families in one tet_batch (no bound on the
    length of its alternating sum), the column factors in one batched inversion.  The same labels and the same values
    as sixj_families_batch, without the row recurrence."""
    p = mp.p; K = mp.K; out = {}; specs = []; seen = set()
    for (x, z) in pairs:
        if (x, z) in seen: continue
        seen.add((x, z))
        ys = [y for y in range((x + n) % 2, min(x, z) + n + 1, 2) if adm(x, n, y) and adm(y, n, z)]
        es = [e for e in range(0, min(2 * n, x + z) + 1, 2) if adm(n, n, e) and adm(x, e, z)]
        if not ys or not es: out[(x, z)] = (ys, es, np.zeros((len(ys), len(es), K), dtype=np.int64)); continue
        specs.append((x, z, ys, es))
    i = 0
    while i < len(specs):
        batch, count = [], 0
        while i < len(specs) and (not batch or count + len(specs[i][2]) * len(specs[i][3]) <= tuple_budget):
            batch.append(specs[i]); count += len(specs[i][2]) * len(specs[i][3]); i += 1
        lab = np.array([(x, z, y, n, n, e) for (x, z, ys, es) in batch for y in ys for e in es], dtype=np.int64)
        vals, ok = tet_batch(mp, lab, kmax_allowed=1 << 30)
        assert ok[vals.any(axis=1)].all()
        cf = np.array([(x, z, e) for (x, z, ys, es) in batch for e in es], dtype=np.int64)
        th = theta_batch(mp, cf[:, 0], cf[:, 1], cf[:, 2]) * theta_batch(mp, np.full(len(cf), n), np.full(len(cf), n), cf[:, 2]) % p
        colf = delta_batch(mp, cf[:, 2]) * inv_vec(th, p) % p
        off = cpos = 0
        for (x, z, ys, es) in batch:
            B, Bp = len(ys), len(es)
            F = vals[off:off + B * Bp].reshape(B, Bp, K) * colf[cpos:cpos + Bp][None] % p
            out[(x, z)] = (ys, es, F); off += B * Bp; cpos += Bp
    return out

def cup_amplitudes_direct(mp, n, x, ys):
    """cup_amplitudes with the 6j entry computed directly: A(x, y) = theta(x,0,x) theta(n,n,0) / Delta_0 *
    recouple(x, n, y, n, x, 0) * Delta_y / (theta(x,n,y) theta(y,n,x))."""
    out = np.zeros((len(ys), mp.K), dtype=np.int64)
    w0 = mp.mul(mp.mul(mp.theta(x, 0, x), mp.theta(n, n, 0)), mp.Delta_inv(0))
    for b, y in enumerate(ys):
        if not adm(x, n, y): continue
        Dy = mp.mul(mp.Delta(y), mp.inv(mp.mul(mp.theta(x, n, y), mp.theta(y, n, x))))
        out[b] = mp.mul(mp.mul(mp.recouple(x, n, y, n, x, 0), w0), Dy)
    return out

_PLAT_SEQ = {}
def admissible_sequences(n, L):
    """The admissible free comb labels (c_1, ..., c_{L-3}) of L = 2b strands of colour n, as an (ns, L-3) int64 array in
    lexicographic order: c_0 = n, (c_{k-1}, n, c_k) admissible, c_k <= min((k+1) n, (L-1-k) n), and (c_{L-3}, n, n)
    admissible (c_{L-2} = n, c_{L-1} = 0).  Built column by column; cached per (n, L)."""
    key = (n, L)
    if key in _PLAT_SEQ: return _PLAT_SEQ[key]
    S = np.zeros((1, 0), dtype=np.int64); prev = np.array([n], dtype=np.int64)
    for k in range(1, L - 2):
        hi = min((k + 1) * n, (L - 1 - k) * n)
        lo_ = np.abs(prev - n); up = np.minimum(prev + n, hi)
        cnt = np.maximum((up - lo_) // 2 + 1, 0)
        rep = np.repeat(np.arange(len(prev)), cnt)
        offs = np.arange(int(cnt.sum())) - np.repeat(np.cumsum(cnt) - cnt, cnt)
        c = lo_[rep] + 2 * offs
        S = np.concatenate([S[rep], c[:, None]], axis=1); prev = c
    keep = np.array([adm(int(c), n, n) for c in prev], dtype=bool) if len(prev) else np.zeros(0, dtype=bool)
    S = np.ascontiguousarray(S[keep])
    if len(_PLAT_SEQ) > 8: _PLAT_SEQ.clear()
    _PLAT_SEQ[key] = S
    return S

def _seq_col(S, k, n, L):
    """The comb label c_k of every sequence: 0 at k = -1 (vacuum) and k = L-1 (root), n at k = 0 and k = L-2."""
    if k == -1 or k == L - 1: return np.zeros(len(S), dtype=np.int64)
    if k == 0 or k == L - 2: return np.full(len(S), n, dtype=np.int64)
    return S[:, k - 1]

def _pair_lookup(a, b):
    """(unique (a, b) pairs of non-negative labels as a list of int tuples, index of each row's pair)."""
    R = int(max(a.max(initial=0), b.max(initial=0))) + 1
    u, inv = np.unique(a.astype(np.int64) * R + b, return_inverse=True)
    return [(int(v) // R, int(v) % R) for v in u], inv.reshape(-1)

def _row_ids(A):
    """Group index of every row of the label array A (equal rows, equal index): one integer key per row in mixed
    radix when it fits in int64, else numpy's row-wise unique."""
    if A.shape[1] == 0: return np.zeros(len(A), dtype=np.int64)
    R = int(A.max(initial=0)) + 1
    if A.shape[1] * np.log2(R) < 62:
        key = np.zeros(len(A), dtype=np.int64)
        for j in range(A.shape[1]): key = key * R + A[:, j]
        return np.unique(key, return_inverse=True)[1].reshape(-1)
    return np.unique(A, axis=0, return_inverse=True)[1].reshape(-1)

_PLAT_PAIRS = {}
def _seq_pairs(S, k1, k2, n, L):
    """_pair_lookup of the comb labels c_k1, c_k2 of the admissible sequences S = admissible_sequences(n, L), cached."""
    key = (n, L, k1, k2)
    if key not in _PLAT_PAIRS:
        if len(_PLAT_PAIRS) > 256: _PLAT_PAIRS.clear()
        _PLAT_PAIRS[key] = _pair_lookup(_seq_col(S, k1, n, L), _seq_col(S, k2, n, L))
    return _PLAT_PAIRS[key]

def cup_vector_sparse(mp, n, L, matching, S, direct=False):
    """<comb sequence | cups of `matching`> for every row of S: the product, over the peel plan of the pairing, of the
    cup amplitude A(c_source, c_free), times [c_forced = c_source] (cup_state on the admissible sequences)."""
    p = mp.p; ns = len(S)
    V = np.ones((ns, mp.K), dtype=np.int64); alive = np.ones(ns, dtype=bool)
    amp = cup_amplitudes_direct if direct else cup_amplitudes
    for f, s, d in cup_plan([frozenset(x) for x in matching], L):
        alive &= _seq_col(S, d, n, L) == _seq_col(S, s, n, L)
        pairs, inv = _seq_pairs(S, s, f, n, L)
        byx = {}
        for (x, y) in pairs: byx.setdefault(x, []).append(y)
        tab = {}
        for x, ys in byx.items():
            A = amp(mp, n, x, ys)
            for t, y in enumerate(ys): tab[(x, y)] = A[t]
        V = V * np.stack([tab[pr] for pr in pairs])[inv] % p
    V[~alive] = 0
    return V

def metric_vector_sparse(mp, n, L, S):
    """The Kauffman-Lins norm Delta_n prod_{k=1}^{L-2} theta(c_{k-1}, n, c_k) / Delta_{c_k} of every row of S."""
    p = mp.p; G = np.tile(mp.Delta(n) % p, (len(S), 1))
    for k in range(1, L - 1):
        pairs, inv = _seq_pairs(S, k - 1, k, n, L)
        f = np.stack([mp.mul(mp.theta(x, n, y), mp.Delta_inv(y)) for x, y in pairs])
        G = G * f[inv] % p
    return G

_PLAT_AXES = {}
def _letter_groups(S, k, n, L):
    """For a letter +-k (2 <= k <= L-2): the sequences grouped by their neighbour pair (x, z) = (c_{k-2}, c_k), and
    inside a pair by all labels other than c_{k-1}: a list of (x, z, rows of S, group index of each, groups, c_{k-1}
    of each).  Cached per (n, L, k)."""
    key = (n, L, k)
    if key in _PLAT_AXES: return _PLAT_AXES[key]
    ya = k - 2
    rowid = _row_ids(np.delete(S, ya, axis=1))
    pairs, pinv = _seq_pairs(S, k - 2, k, n, L)
    order = np.argsort(pinv, kind='stable'); cuts = np.cumsum(np.bincount(pinv, minlength=len(pairs)))[:-1]
    out = []
    for (a, c), sel in zip(pairs, np.split(order, cuts)):
        ur, inv = np.unique(rowid[sel], return_inverse=True)
        out.append((a, c, sel, inv.reshape(-1), len(ur), S[sel, ya]))
    if len(_PLAT_AXES) > 64: _PLAT_AXES.clear()
    _PLAT_AXES[key] = out
    return out

def plat_closure_sparse(mp, word, b, n, bottom=None, top=None, direct=None):
    """plat_closure_general on the admissible comb label sequences only (see above): the same number, with memory
    and time proportional to the admissible count.  direct (default MJ_PLAT_SIXJ == 'direct'): direct 6j families and
    sigma_1 by its generator block.  The points are split into batches when the
    state (sequences x points) would exceed MJ_PLAT_ENTRIES int64 entries."""
    if direct is None: direct = PLAT_SIXJ == 'direct'
    if b == 1: return plat_closure_general(mp, word, 1, n, bottom, top)
    p = mp.p; K = mp.K; L = 2 * b
    for l in word:
        if not 1 <= abs(l) <= L - 1: raise ValueError("letter %d outside 1..%d on %d strands" % (l, L - 1, L))
    S = admissible_sequences(n, L); ns = len(S)
    if ns * K > PLAT_STATE_ENTRIES and K > 1:
        step = max(1, PLAT_STATE_ENTRIES // max(ns, 1))
        parts = []
        for s in range(0, K, step):
            sub = ModPoints(p, mp.a[s:s + step])
            if hasattr(mp, 'qftab_L'): sub.qftab_L = mp.qftab_L
            parts.append(plat_closure_sparse(sub, word, b, n, bottom, top, direct))
        return np.concatenate(parts)
    std = [(2 * i + 1, 2 * i + 2) for i in range(b)]
    V = cup_vector_sparse(mp, n, L, bottom or std, S, direct)
    cache = {}
    def blocks(pairs, s):
        need = [pr for pr in pairs if pr + (s,) not in cache]
        if need:
            for pr, v in generator_blocks_batch(mp, need, n, s, direct=direct).items(): cache[pr + (s,)] = v
    for letter in word:
        k = abs(letter); s = 1 if letter > 0 else -1
        if k == 1 and not direct:                           # strands 1, 2: the twist on c_1
            cs = np.unique(S[:, 0])
            tw = np.stack([mp.twist(n, n, int(c), s) for c in cs])
            V = V * tw[np.searchsorted(cs, S[:, 0])] % p; continue
        if k == 1 or k == L - 1:                            # c_{k-1} fixed (n): a 1 x 1 block per neighbour pair
            pairs, inv = _seq_pairs(S, k - 2, k, n, L)
            blocks(pairs, s)
            fac = []
            for pr in pairs:
                ys, R = cache[pr + (s,)]
                if R is None or not ys: fac.append(np.zeros(K, dtype=np.int64)); continue
                assert ys == [n], (pr, ys)
                fac.append(host(R)[:, 0, 0])
            V = V * np.stack(fac)[inv] % p; continue
        groups = _letter_groups(S, k, n, L)
        blocks([(a, c) for a, c, _, _, _, _ in groups], s)
        Vn = np.zeros_like(V)
        for a, c, sel, inv, nr, ylab in groups:
            ys, R = cache[(a, c, s)]
            if R is None or not ys: continue
            pos = np.full(max(ys) + 1, -1, dtype=np.int64); pos[ys] = np.arange(len(ys))
            cols = pos[ylab]; assert (cols >= 0).all()
            W = np.zeros((K, nr, len(ys)), dtype=np.int64)
            W[:, inv, cols] = V[sel].T
            out = host(matmul_dev(p, dev(W), R))            # out[r, y'] = sum_y W[r, y] R[y, y'] (row vectors)
            Vn[sel] = out[:, inv, cols].T
        V = Vn
    Q = cup_vector_sparse(mp, n, L, top or std, S, direct); G = metric_vector_sparse(mp, n, L, S)
    return (Q * G % p * V % p).sum(axis=0) % p

def plat_dense_states(n, b):
    """Size of plat_closure_general's state tensor per point (the product of the comb label ranges)."""
    return int(np.prod([len(a) for a in comb_axes(n, 2 * b)])) if b >= 2 else 1

def plat_engine_for(n, b, engine=None):
    """Which plat engine plat_closure runs: MJ_PLAT_ENGINE / engine 'dense' or 'sparse', else ('auto') the sparse one
    for b >= 3 or a dense state above MJ_PLAT_DENSE labels per point, the dense one otherwise (b <= 2: small)."""
    engine = (engine or PLAT_ENGINE)
    if engine in ('dense', 'sparse'): return engine
    return 'sparse' if b >= 3 or plat_dense_states(n, b) > PLAT_DENSE_STATES else 'dense'

def plat_closure(mp, word, b, n, bottom=None, top=None, engine=None, direct=None):
    """The plat closure <caps | word | cups> on 2b strands of colour n, by the engine plat_engine_for picks.  Direct 6j
    families (direct, or MJ_PLAT_SIXJ=direct) are a sparse-engine switch, so they force the sparse engine."""
    if direct is None: direct = PLAT_SIXJ == 'direct'
    if direct or plat_engine_for(n, b, engine) == 'sparse': return plat_closure_sparse(mp, word, b, n, bottom, top, direct)
    return plat_closure_general(mp, word, b, n, bottom, top)

def matmul_mod(p, X, Y):
    """Batched (…,B,C)@(…,C,D) over GF(p), choosing the cheapest exact route for this prime and inner dimension.

    float64 represents integers exactly below 2^53.  An unreduced entry of the product is at most C (p-1)^2, so when
    that fits, ONE matmul is exact and nothing else is needed.  It does not fit for a 31-bit prime, hence the usual
    fallback: split into 16-bit limbs and recover the product from three matmuls (Karatsuba on the limbs).  Choosing
    the prime to fit the direct bound is the delayed-reduction regime FFLAS-FFPACK works in, and it is worth about
    3.7x here -- but the bound depends on the matrix size, which grows with the colour, so the choice is made per
    call rather than fixed.  Primes of different sizes mix freely: CRT only needs them distinct, so small primes can
    be added to a run whose earlier residues were computed with large ones."""
    # int(), deliberately: with a numpy integer p, (p-1)**2 overflows int64 to a negative number, the test passes
    # and the inexact route is taken silently.  Python ints do not overflow.
    if int(X.shape[-1]) * (int(p) - 1) ** 2 < (1 << 53):
        return (X.astype(np.float64) @ Y.astype(np.float64)).astype(np.int64) % p
    Xh = (X >> 16).astype(np.float64); Xl = (X & 0xFFFF).astype(np.float64)
    Yh = (Y >> 16).astype(np.float64); Yl = (Y & 0xFFFF).astype(np.float64)
    Phh = Xh @ Yh; Pll = Xl @ Yl; Pm = (Xh + Xl) @ (Yh + Yl) - Phh - Pll
    Phh = Phh.astype(np.int64) % p; Pll = Pll.astype(np.int64) % p; Pm = Pm.astype(np.int64) % p
    return (Phh * ((1 << 32) % p) + Pm * 65536 + Pll) % p

class BraidRep(object):
    """rho_j of the 3-strand (or 4-plat sigma_2) braid generators on the (1,2)-fusion basis, colour n, total label j,
    as batched (K, B, B) matrices over GF(p)."""
    def __init__(self, mp, n, j, table=None):
        self.mp = mp; self.p = mp.p; self.n = n; self.j = j
        if table is not None: cs, es, U = table
        elif hasattr(mp, 'sixj_cache') and j in mp.sixj_cache: cs, es, U = mp.sixj_cache[j]
        else: cs, es, U = (sixj_rows_fast if SIXJ_FAST else sixj_rows)(mp, n, j)
        self.cs = cs; self.B = len(cs)
        self.Ut = dev(np.ascontiguousarray(U.transpose(2, 0, 1))) if cs else None   # (K, B, Bp), device-resident
        self.es = es
        if cs:   # D2[c] = Delta_c / (theta(n,n,c) theta(n,j,c)): one batched inversion for the whole table
            ca = np.array(cs, dtype=np.int64)
            th = theta_batch(mp, n, n, ca) * theta_batch(mp, n, j, ca) % mp.p; De = delta_batch(mp, ca)
            self.D2 = dev((De * inv_vec(th, mp.p) % mp.p).T)
        else: self.D2 = None
        self.F = {}; self.d1 = {}
    def diag1(self, sign, r=1):
        key = (sign, r)
        if key not in self.d1:
            d = np.stack([self.mp.twist(self.n, self.n, c, sign) for c in self.cs]).T    # (K,B) host
            self.d1[key] = dev(pow_vec(d, r, self.p) if r > 1 else d)
        return self.d1[key]
    def sigma2(self, sign, r=1):
        """rho_j(sigma_2^r) as a (K, B, B) matrix -- ONE matmul for any r.

        sigma_2 = U diag(tw * g) U^T diag(D2) with g_e = theta(n,j,e) theta(n,n,e) / Delta_e, and U diag(g) is the
        inverse of U^T diag(D2), so U^T diag(D2) U = diag(g)^-1 and the middle of a product collapses:

            sigma_2^2 = U diag(tw g) [diag(g)^-1] diag(tw g) U^T diag(D2) = U diag(tw^2 g) U^T diag(D2),

        and inductively sigma_2^r = U diag(tw^r g) U^T diag(D2).  Raising the twist eigenvalues to the r-th power is
        O(B) per point; the old recursion cost r - 1 extra B x B x B products for the same answer."""
        key = (sign, r)
        if key not in self.F:
            mp, n, j = self.mp, self.n, self.j
            ea = np.array(self.es, dtype=np.int64)
            De = delta_batch(mp, ea); Dei = inv_vec(De, mp.p)                                  # one batched inversion
            tw = np.stack([mp.twist(n, n, e, sign) for e in self.es])
            if r > 1: tw = pow_vec(tw, r, mp.p)
            w = dev((tw * theta_batch(mp, n, j, ea) % mp.p * theta_batch(mp, n, n, ea) % mp.p * Dei % mp.p).T)   # (K,Bp)
            M = matmul_dev(self.p, (self.Ut * w[:, None, :]) % self.p, transpose12(self.Ut))
            self.F[key] = (M * self.D2[:, None, :]) % self.p
        return self.F[key]
    def trace_word(self, word):
        """tr rho_j(word), without forming the last product.

        tr(R M) = sum_{a,b} R_ab M_ba and tr(R diag(d)) = sum_a R_aa d_a, so the final factor never needs a matmul.
        The sum is over B^2 unreduced residues below p: B < 2^11 and p < 2^31 here, so it stays well inside int64."""
        runs = []; i = 0; L = len(word)
        while i < L:
            letter = word[i]; k = abs(letter); s = 1 if letter > 0 else -1
            r = 1
            while i + r < L and word[i + r] == letter: r += 1
            runs.append(('d', self.diag1(s, r)) if k in (1, 3) else ('m', self.sigma2(s, r)))
            i += r
        if not runs: return self.mp.scal(self.B)
        # A diagonal factor is never a matmul: diag(v) M scales rows and M diag(v) scales columns.  Carrying a pending
        # diagonal instead of materialising diag(v) as a matrix is what removes the last product for an alternating
        # word -- sigma_1^a sigma_2^b sigma_1^c sigma_2^d then costs one matmul per j, the one that builds sigma_2^b.
        kind_R, R = None, None                                     # None | ('d', vector) | ('m', matrix)
        for kind, F in runs[:-1]:
            if kind == 'd':
                if kind_R is None: kind_R, R = 'd', F
                elif kind_R == 'd': R = R * F % self.p
                else: R = (R * F[:, None, :]) % self.p
            else:
                if kind_R is None: kind_R, R = 'm', F
                elif kind_R == 'd': kind_R, R = 'm', (F * R[:, :, None]) % self.p
                else: R = matmul_dev(self.p, R, F)
        kind, F = runs[-1]
        if kind_R is None:                                         # a single factor: trace it directly
            return trace_dev(F, self.p) if kind == 'm' else host(F).sum(axis=1) % self.p
        if kind_R == 'd':                                          # diag(R) times the last factor
            if kind == 'd': return (host(R) * host(F) % self.p).sum(axis=1) % self.p
            return (host(R) * host(F)[:, np.arange(self.B), np.arange(self.B)] % self.p).sum(axis=1) % self.p
        if kind == 'd': return (host(R)[:, np.arange(self.B), np.arange(self.B)] * host(F) % self.p).sum(axis=1) % self.p
        return (host(R) * host(transpose12(F)) % self.p).reshape(self.mp.K, -1).sum(axis=1) % self.p
    def act_word(self, R, word):
        """Right-multiply the (K, B, B) matrix R (or None = identity) by rho(word); sigma_1 = diagonal, sigma_2 = dense.
        Device-resident on the mlx backend."""
        i = 0; L = len(word)
        while i < L:
            letter = word[i]; k = abs(letter); s = 1 if letter > 0 else -1
            r = 1
            while i + r < L and word[i + r] == letter: r += 1
            if k in (1, 3):
                d = self.diag1(s, r)
                R = (eye_dev(self.mp.K, self.B) * d[:, None, :]) % self.p if R is None else (R * d[:, None, :]) % self.p
            else:
                Fr = self.sigma2(s, r)
                R = Fr if R is None else matmul_dev(self.p, R, Fr)
            i += r
        return R

def markov_closure_fast(mp, word, n):
    """Markov closure of a 3-strand braid, colour n: sum_j Delta_j tr rho_j(beta)."""
    total = np.zeros(mp.K, dtype=np.int64)
    js = list(range((3 * n) % 2, 3 * n + 1, 2))
    def use(j, table):
        nonlocal total
        rep = BraidRep(mp, n, j, table=table)
        if rep.B == 0: return
        total = mp.add(total, mp.mul(mp.Delta(j), rep.trace_word(word)))
    if SIXJ_FAST:
        if not hasattr(mp, 'qftab_L'): mp.qftab_L = 3 * n + 4
        for group in sixj_table_groups(mp, n, js):          # memory bounded by the group budget; tables freed after use
            for j, cs, es, U in group: use(j, (cs, es, U))
    else:
        for j in js: use(j, None)
    return total

def plat_closure_fast(mp, word, n):
    """4-plat, colour n: state = row vector over the channel c of strands (1,2), total label 0."""
    rep = BraidRep(mp, n, n)
    B = rep.B; K = mp.K
    vec = np.zeros((K, 1, B), dtype=np.int64); vec[:, 0, 0] = 1; vec = dev(vec)
    for letter in word:
        k = abs(letter); s = 1 if letter > 0 else -1
        if k in (1, 3): vec = (vec * rep.diag1(s)[:, None, :]) % mp.p
        else: vec = matmul_dev(mp.p, vec, rep.sigma2(s))
    return mp.mul(host(vec[:, 0, 0]), mp.mul(mp.Delta(n), mp.Delta(n)))

# ----------------------------------------------------------------------------------------------
# slow reference closures (v1)
def plat_closure_mod(mp, word, n):
    cs = list(range(0, 2 * n + 1, 2))
    vec = {0: np.ones(mp.K, dtype=np.int64)}
    for letter in word:
        k = abs(letter); sign = 1 if letter > 0 else -1
        if k in (1, 3):
            vec = {c: mp.mul(v, mp.twist(n, n, c, sign)) for c, v in vec.items()}
        else:
            _, M = mp.fsandwich(n, n, n, sign)
            new = {}
            for c, v in vec.items():
                for c2 in cs:
                    m = M.get((c, c2))
                    if m is None: continue
                    t = mp.mul(v, m)
                    new[c2] = mp.add(new[c2], t) if c2 in new else t
            vec = new
    v0 = vec.get(0, np.zeros(mp.K, dtype=np.int64))
    return mp.mul(v0, mp.mul(mp.Delta(n), mp.Delta(n)))

def markov_closure_mod(mp, word, m, n):
    """(slow reference) The Markov closure of an m-strand braid, colour n: sum_j Delta_j tr rho_j(beta) for m <= 3; for
    m >= 4 the dense plat engine on the same word with nested cups and caps (markov_to_plat), the same closure."""
    total = np.zeros(mp.K, dtype=np.int64)
    if m >= 4:
        return plat_closure_general(mp, word, m, n, nested_pairing(m), nested_pairing(m))
    if m == 1: return mp.Delta(n)
    if m == 2:
        for j in range(0, 2 * n + 1, 2):
            v = np.ones(mp.K, dtype=np.int64)
            for letter in word: v = mp.mul(v, mp.twist(n, n, j, 1 if letter > 0 else -1))
            total = mp.add(total, mp.mul(mp.Delta(j), v))
        return total
    assert m == 3
    for j in range((3 * n) % 2, 3 * n + 1, 2):
        basis = [c for c in range(0, 2 * n + 1, 2) if adm(c, n, j)]
        if not basis: continue
        Fpos = mp.fsandwich(n, j, n, 1)[1]; Fneg = mp.fsandwich(n, j, n, -1)[1]
        tr = np.zeros(mp.K, dtype=np.int64)
        for c0 in basis:
            vec = {c0: np.ones(mp.K, dtype=np.int64)}
            for letter in word:
                k = abs(letter); sign = 1 if letter > 0 else -1
                if k == 1:
                    vec = {c: mp.mul(v, mp.twist(n, n, c, sign)) for c, v in vec.items()}
                else:
                    M = Fpos if sign > 0 else Fneg
                    new = {}
                    for c, v in vec.items():
                        for c2 in basis:
                            mm = M.get((c, c2))
                            if mm is None: continue
                            t = mp.mul(v, mm)
                            new[c2] = mp.add(new[c2], t) if c2 in new else t
                    vec = new
            if c0 in vec: tr = mp.add(tr, vec[c0])
        total = mp.add(total, mp.mul(mp.Delta(j), tr))
    return total

# ----------------------------------------------------------------------------------------------
# Markov closures on any number of strands, as plats.  The Markov closure of an m-strand braid is the plat closure of
# the SAME word on 2m strands with nested cups and caps, bottom = top = (i, 2m+1-i): strand i leaves the top of the
# braid, its cap takes it to position 2m+1-i, it runs straight down to the right of the braid (the letters only touch
# strands 1..m) and its cup brings it back to i.  The same diagram, the same crossings, the same blackboard framing:
# every braid strand points up, so the writhe is the exponent sum, and b = m (lean/JonesRec: Plat.ofBraid).  So the
# plat engine evaluates any m-strand braid; the 3-strand Markov engine (markov_closure_fast) stays the 3-strand path.

def nested_pairing(m):
    """The nested cups (and caps) of the Markov closure on m strands drawn as a 2m-plat: (i, 2m+1-i), i = 1..m."""
    return [[i, 2 * m + 1 - i] for i in range(1, m + 1)]

def markov_to_plat(word, m):
    """The 2m-plat of the Markov closure of the m-strand braid `word`: {'b': m, 'bottom', 'top' (nested), 'writhe'
    (the exponent sum)}.  Letters must be in 1..m-1."""
    if m < 1 or not all(1 <= abs(l) <= m - 1 for l in word):
        raise ValueError("a braid on %d strands has letters in 1..%d: %s" % (m, m - 1, word))
    return {'b': m, 'bottom': nested_pairing(m), 'top': nested_pairing(m), 'writhe': sum(1 if l > 0 else -1 for l in word)}

def _plat_step(pos, letter):
    k = abs(letter)
    return k + 1 if pos == k else (k if pos == k + 1 else pos)

def plat_traverse(word, bottom, top, L):
    """Walk the plat closure of an L-strand word with cups `bottom` and caps `top`: (components, orient), orient[(t, i)]
    = +1 (up) or -1 (down) for the strand segment at position i between letters t-1 and t (t = 0 bottom, |w| top).
    Each component is entered at its smallest bottom point, going up (so every strand of a Markov closure drawn as a
    nested plat points up)."""
    W = len(word); bm = {}; tm = {}
    for a, b in bottom: bm[a] = b; bm[b] = a
    for a, b in top: tm[a] = b; tm[b] = a
    if sorted(bm) != list(range(1, L + 1)) or sorted(tm) != list(range(1, L + 1)):
        raise ValueError("the pairings must cover 1..%d: %s, %s" % (L, bottom, top))
    orient = {}; comps = 0
    for start in range(1, L + 1):
        if (0, start) in orient: continue
        comps += 1; level, pos, d = 0, start, 1
        while (level, pos) not in orient:
            orient[(level, pos)] = d
            if d == 1:
                if level == W: pos = tm[pos]; d = -1
                else: pos = _plat_step(pos, word[level]); level += 1
            else:
                if level == 0: pos = bm[pos]; d = 1
                else: level -= 1; pos = _plat_step(pos, word[level])
    assert len(orient) == L * (W + 1)
    return comps, orient

def plat_writhe_general(word, bottom, top, L):
    """Writhe of the plat closure with any non-crossing pairings (a knot, or a link oriented by plat_traverse): a
    positive letter is a positive crossing when both strands run the same way (plat_writhe's convention)."""
    comps, orient = plat_traverse(word, bottom, top, L)
    return sum((1 if l > 0 else -1) * (1 if orient[(i, abs(l))] == orient[(i, abs(l) + 1)] else -1)
               for i, l in enumerate(word))

def is_plat_knot(word, bottom, top, L):
    """The scope test of a plat presentation: L even, letters in 1..L-1, both pairings non-crossing perfect matchings of
    1..L (cup_plan peels them), and the closure has one component."""
    if L < 2 or L % 2 or not all(1 <= abs(l) <= L - 1 for l in word): return False
    for pr in (bottom, top):
        if sorted(x for q in pr for x in q) != list(range(1, L + 1)) or any(len(q) != 2 for q in pr): return False
        try: cup_plan([frozenset(q) for q in pr], L)
        except ValueError: return False
    return plat_traverse(word, bottom, top, L)[0] == 1

def plat_anti(word, bottom, top, L):
    """Lean's platAnti (Engine/Plat/Data.lean): the number of letters whose two strands run opposite ways in
    plat_traverse's orientation (the letters plat_writhe_general counts with the opposite of their sign)."""
    comps, orient = plat_traverse(word, bottom, top, L)
    return sum(1 for i, l in enumerate(word) if orient[(i, abs(l))] != orient[(i, abs(l) + 1)])

def loops_bt(bottom, top, L):
    """Lean's loopsBT: the circles of the cups and caps alone (the components of the plat of the empty word)."""
    return plat_traverse([], bottom, top, L)[0]

def plat_parity(word, bottom, top, L):
    """The plat parity in the plan's loops form: platWrithe + platAnti + loopsBT + 1 is even.  Lean's predicate is
    PlatParity (Recon/Plat/Twist.lean), the same sum with |Eword| in place of loopsBT (plat_parity_lean): the form the
    q-variable fact uses (the twist phase (-1)^(n (wr + anti + |Eword| + 1)) is 1, so the A-exponents of the plat's
    coloured Jones polynomial are divisible by 4).  |Eword| = loopsBT (mod 2), hence the two forms agree, on every
    plat tested (skein/test_plat_cert.py), but that is not proved; neither is that every plat knot has the parity
    (the plan's platParity_of_knot), which is why --certify has Lean decide PlatParity for the run's plat."""
    return (plat_writhe_general(word, bottom, top, L) + plat_anti(word, bottom, top, L) + loops_bt(bottom, top, L) + 1) % 2 == 0

def _ncp_move(c, i):
    """The pairing (partner tuple, 1-based) after e_i acts on the cup side of the pairing c: i, i+1 are paired and their
    old partners are joined.  None when c already pairs i with i+1 (e_i would close a loop)."""
    if c[i] == i + 1: return None
    c = list(c); a, b = c[i], c[i + 1]
    c[i], c[i + 1], c[a], c[b] = i + 1, i, b, a
    return tuple(c)

_EWORD_PATHS = {}
def ncp_path(pairing, L):
    """A shortest sequence of letters e_i taking the standard pairing (1,2)(3,4)... of 1..L to `pairing`: each e_i is
    stacked on the open ends of the pairing so far, its cap joining the old partners of i and i+1 and its cup pairing
    i with i+1, and never closes a loop (_ncp_move).  Found by breadth-first search with the moves tried in the order
    i = 1..L-1, so the sequence is determined by the pairing.  Every non-crossing perfect pairing is reached:
    (1,4)(2,3) from the standard one by [2], the nested (1,6)(2,5)(3,4) by [2, 4, 3]."""
    target = [0] * (L + 1)
    for a, b in pairing: target[a], target[b] = b, a
    target = tuple(target)
    if L not in _EWORD_PATHS:
        std = tuple([0] + [i + 1 if i % 2 else i - 1 for i in range(1, L + 1)])
        prev = {std: None}; queue = [std]
        for c in queue:
            for i in range(1, L):
                d = _ncp_move(c, i)
                if d is not None and d not in prev: prev[d] = (c, i); queue.append(d)
        _EWORD_PATHS[L] = prev
    prev = _EWORD_PATHS[L]
    if target not in prev: raise ValueError("not a non-crossing perfect pairing of 1..%d: %s" % (L, pairing))
    path = []
    while prev[target] is not None: target, i = prev[target]; path.append(i)
    return path[::-1]

def plat_cup_plan(pairing, L):
    """Lean's planOf L p (Engine/Plat/Data.lean): peel the remaining positions 1..L, each time at the leftmost pair of
    adjacent remaining positions that `pairing` pairs (either order), recording its index among the remaining
    positions; None when no remaining adjacent pair is paired (the pairing crosses, or does not cover 1..L).  The
    indices are cup_plan's peel positions j."""
    pos = list(range(1, L + 1)); plan = []
    pr = {frozenset(q) for q in pairing}
    while pos:
        j = next((j for j in range(len(pos) - 1) if frozenset((pos[j], pos[j + 1])) in pr), None)
        if j is None: return None
        plan.append(j); del pos[j:j + 2]
    return plan

def eword_plan0(bot, top):
    """Lean's ewordPlan0 (Recon/Plat/Word.lean), cables from 0, first letter first: for plans m :: bot, t :: top the
    letters t, ..., 1, then 0, then the word of bot, top shifted by 2, then 1, ..., m; [] when a plan is empty."""
    if not bot or not top: return []
    m, t = bot[0], top[0]
    return [i + 1 for i in reversed(range(t))] + [0] + [i + 2 for i in eword_plan0(bot[1:], top[1:])] + [i + 1 for i in range(m)]

def plat_eword(bottom, top, L):
    """Lean's Eword P (Recon/Plat/Word.lean): ewordPlan0 of the insertion plans (plat_cup_plan) of the bottom and top
    pairings, letters shifted to start at 1, first letter first (bottom to top).  platWord P = word ++ Eword: the plat
    closure of beta is the trace closure of beta ++ Eword on the same L strands, with no loop factor
    (platBracket_eq_trW).  [1, 3] for a 4-plat, [1, 3, 5, 2] for 9_42's 6-plat, m^2 letters for the nested 2m-plat.
    |Eword| enters the crude plat radius and bound (plat_radius, lean_coeff_bound_p: a cabled e_j costs (2n, 2^n)) and
    the plat parity.  Raises ValueError on a pairing that is not a non-crossing perfect pairing of 1..L (Lean's
    cupPlan falls back to [] there, but IsPlat refuses such a plat)."""
    plans = [plat_cup_plan(p, L) for p in (bottom, top)]
    if any(pl is None or 2 * len(pl) != L or 2 * len(p) != L for pl, p in zip(plans, (bottom, top))):
        raise ValueError("not a non-crossing perfect pairing of 1..%d: %s, %s" % (L, bottom, top))
    return [i + 1 for i in eword_plan0(*plans)]

def is_plat(word, bottom, top, L):
    """Lean's IsPlat (Engine/Plat/Data.lean): b = L/2 >= 1, letters in 1..L-1, and both pairings IsNCPairing (L/2
    pairs, and planOf peels them: plat_cup_plan is not None)."""
    if bottom is None or top is None: return False
    return L >= 2 and L % 2 == 0 and all(1 <= abs(l) <= L - 1 for l in word) and \
        all(2 * len(p) == L and all(len(q) == 2 for q in p) and plat_cup_plan(p, L) is not None for p in (bottom, top))

def plat_parity_lean(word, bottom, top, L):
    """Lean's PlatParity P (Recon/Plat/Twist.lean): platWrithe + platAnti + |Eword| + 1 is even -- the hypothesis hpar of
    the plat certification theorems (Recon/Plat/QSound.lean), which the per-run Lean check decides for the run's
    plat.  For an IsPlat plat only (plat_eword raises otherwise)."""
    return (plat_writhe_general(word, bottom, top, L) + plat_anti(word, bottom, top, L)
            + len(plat_eword(bottom, top, L)) + 1) % 2 == 0

def plat_scope(word, bottom, top, L):
    """The scope of the plat theorems (pipeline_sound_q_leP, jonesQP_supportedIn_le): IsPlatKnot P (is_plat and one
    component) and PlatParity P, by the Python mirrors; the per-run Lean check decides both again under --certify."""
    return is_plat(word, bottom, top, L) and plat_traverse(word, bottom, top, L)[0] == 1 and \
        plat_parity_lean(word, bottom, top, L)

def word_perm_m(word, m):
    """The permutation of an m-braid word (letter +-k swaps positions k, k+1), as the image tuple of (0, ..., m-1)."""
    pos = list(range(m))
    for l in word:
        k = abs(l) - 1; pos[k], pos[k + 1] = pos[k + 1], pos[k]
    return tuple(pos)

def is_knot_word_m(word, m):
    """Lean's IsKnotWordM (m = k + 1 strands): letters in 1..m-1 and the permutation of the word is one m-cycle, so the
    Markov closure has one component.  At m = 3 this is is_knot_word3."""
    if m < 1 or not all(1 <= abs(l) <= m - 1 for l in word): return False
    perm = word_perm_m(word, m); i, length = perm[0], 1
    while i != 0: i = perm[i]; length += 1
    return length == m

def sAM(word, m):
    """Circles of the all-A state of the Markov (trace) closure of the m-braid `word`: the mirror of Lean's
    sAM (m - 1) w (lean/JonesRec/Recon/Le/StatesM.lean: stateCirclesM, the smoothings stacked first letter at the
    bottom, then all m strands closed).  It is also the all-A circle count of the nested 2m-plat the engine evaluates
    (sAM_plat; skein/test_mstrand.py checks the two agree)."""
    return state_circles(word, m, 'markov', True)

def sBM(word, m):
    """Circles of the all-B state of the Markov closure (Lean's sBM)."""
    return state_circles(word, m, 'markov', False)

def sAM_plat(word, m, allA=True):
    """The all-A (allA) or all-B circle count of the nested 2m-plat of the m-braid (markov_to_plat)."""
    return state_circles(word, 2 * m, 'plat2b', allA, nested_pairing(m), nested_pairing(m))

def le_window_m(word, m, n, wr=None):
    """Le's centred A-window of the m-strand Markov closure (the plan's leLoM, leHiM): with k = |w| and wr the exponent sum,
    hi = k n^2 + 2n(sAM - 1) - wr(n^2 + 2n), lo = -k n^2 - 2n(sBM - 1) - wr(n^2 + 2n); returns (lo, hi).  At m = 3 it
    is le_window_a(word, 3, 'markov', ...) (sAM = sA, sBM = sB)."""
    if wr is None: wr = sum(1 if l > 0 else -1 for l in word)
    k = len(word); f = wr * (n * n + 2 * n)
    return -k * n * n - 2 * n * (sBM(word, m) - 1) - f, k * n * n + 2 * n * (sAM(word, m) - 1) - f

def markov_nested(m, pres=None):
    """Whether a Markov closure on m strands is evaluated as the nested 2m-plat on the plat engine: every m != 3, and
    m = 3 when the presentation asks for it (pres {'nested': True}, the command line's --nested); otherwise m = 3 runs
    the 3-strand engine markov_closure_fast."""
    return m != 3 or bool((pres or {}).get('nested'))

def closure_engine(route, m, fast=True, n=0, pres=None):
    """The name of the closure engine residue_values / jones_at_points run for (route, m) at colour n (recorded with
    every run)."""
    def plat(b):
        if b == 1: return 'plat_closure_general'
        if PLAT_SIXJ == 'direct' or ENGINE_MIRROR: return 'plat_closure_sparse (direct 6j)'
        return 'plat_closure_%s' % ('sparse' if plat_engine_for(n, b) == 'sparse' else 'general')
    if route == 'plat':
        if fast and ENGINE_MIRROR: return plat(2)
        return 'plat_closure_fast' if fast else 'plat_closure_mod'
    if route == 'plat2b': return plat(m // 2) if fast else 'plat_closure_general'
    if not markov_nested(m, pres): return 'markov_closure_fast' if fast else 'markov_closure_mod'
    if not fast: return 'markov_closure_mod' if m <= 2 or m == 3 else 'nested plat, plat_closure_general'
    return 'nested plat, ' + plat(m)

def closure_record(route, m, fast=True, n=0, pres=None):
    """The engine fields recorded with colour n: closure (closure_engine) and, when that closure builds plat 6j
    families, plat_sixj = the families it actually builds: 'direct' (plat_closure_sparse with direct=True, EngineP's
    algorithm) or 'fast' (the recurrence rows of plat_closure_sparse / plat_closure_general).  plat_closure_fast (the
    4-plat without the engine mirror), the 3-strand engine and the v1 closures build none, and record no plat_sixj,
    whatever MJ_PLAT_SIXJ says."""
    name = closure_engine(route, m, fast, n, pres); rec = {'closure': name}
    if '(direct 6j)' in name: rec['plat_sixj'] = 'direct'
    elif fast and name.split(', ')[-1] in ('plat_closure_sparse', 'plat_closure_general') and \
            not (route == 'plat2b' and m // 2 == 1) and not (route == 'markov' and m == 1):
        rec['plat_sixj'] = 'fast'
    return rec

def closure_values(mp, word, m, route, n, pres=None, fast=True):
    """The unnormalised closure (bracket with n-coloured strands, no framing correction) at the points of mp, by route:
    'plat' the 4-plat (plat_closure_fast), 'plat2b' the 2b-plat (m = 2b) with pres's pairings (plat_closure), 'markov'
    the m-strand Markov closure: markov_closure_fast at m = 3, the nested 2m-plat (markov_to_plat, plat_closure) at any
    other m, and at m = 3 too when pres asks for it (markov_nested).  fast = False takes the v1 / dense reference
    closures.  With ENGINE_MIRROR (--engine-mirror, --certify) every plat closure, the 4-plat route included, is
    plat_closure_sparse with the direct 6j families (Lean's EngineP); the values are the same field elements."""
    direct = True if ENGINE_MIRROR else None
    if route == 'plat':
        if fast and ENGINE_MIRROR: return plat_closure_sparse(mp, word, 2, n, STD4, STD4, direct=True)
        return plat_closure_fast(mp, word, n) if fast else plat_closure_mod(mp, word, n)
    if route == 'plat2b':
        pres = pres or {}
        if not fast: return plat_closure_general(mp, word, m // 2, n, pres.get('bottom'), pres.get('top'))
        return plat_closure(mp, word, m // 2, n, pres.get('bottom'), pres.get('top'), direct=direct)
    if not markov_nested(m, pres): return markov_closure_fast(mp, word, n) if fast else markov_closure_mod(mp, word, 3, n)
    if not fast: return markov_closure_mod(mp, word, m, n)
    P = markov_to_plat(word, m)
    return plat_closure(mp, word, m, n, P['bottom'], P['top'], direct=direct)

STD4 = [[1, 2], [3, 4]]        # the cups and caps of the two-bridge 4-plat (route 'plat', plat_closure_fast)

def plat_writhe(word, m=4):
    L = len(word)
    def step(pos, letter):
        k = abs(letter)
        return k + 1 if pos == k else (k if pos == k + 1 else pos)
    orient = {}; visited = set(); pos = 1; level = 0; d = 1
    while (level, pos, d) not in visited:
        visited.add((level, pos, d)); orient[(level, pos)] = d
        if d == 1:
            if level == L: pos = pos + 1 if pos % 2 == 1 else pos - 1; d = -1
            else: pos = step(pos, word[level]); level += 1
        else:
            if level == 0: pos = pos + 1 if pos % 2 == 1 else pos - 1; d = 1
            else: level -= 1; pos = step(pos, word[level])
    assert len(orient) == m * (L + 1), "plat closure is not a knot"
    w = 0
    for i, letter in enumerate(word):
        k = abs(letter); w += (1 if letter > 0 else -1) * (1 if orient[(i, k)] == orient[(i, k + 1)] else -1)
    return w

def interpolate_window(p, q_pts, values, lo, hi, check_all=False):
    """Laurent polynomial P(q) = sum_{e=lo}^{hi} p_e q^e through (q_pts, values) mod p, by vectorised Newton
    interpolation of Q = q^{-lo} P on the first hi-lo+1 points; verified on the remaining points (None if it fails).
    With check_all the interpolant is evaluated at EVERY point, the interpolation nodes included: that is the
    hypothesis `hval` of Lean's pipeline_sound_q checked literally (the candidate agrees with the engine at each
    sampled point), so nothing about Newton's scheme has to be trusted."""
    n = hi - lo + 1
    assert len(q_pts) >= n + 1, "need more points"
    xs = np.array(q_pts, dtype=np.int64); vs = np.array(values, dtype=np.int64)
    shift = pow_vec(xs, -lo, p) if lo <= 0 else inv_vec(pow_vec(xs, lo, p), p)
    ys = (vs * shift) % p
    coef = ys[:n].copy(); x = xs[:n]
    for k in range(1, n):
        num = (coef[k:] - coef[k - 1:n - 1]) % p
        den = (x[k:] - x[:n - k]) % p
        coef[k:] = (num * inv_vec(den, p)) % p
    poly = np.zeros(1, dtype=np.int64); poly[0] = coef[n - 1]
    for i in range(n - 2, -1, -1):
        new = np.zeros(len(poly) + 1, dtype=np.int64)
        new[1:] = poly
        new[:-1] = (new[:-1] - (poly * x[i]) % p) % p
        new[0] = (new[0] + coef[i]) % p
        poly = new
    xe, ve = (xs, ys) if check_all else (xs[n:], ys[n:])
    acc = np.zeros(len(xe), dtype=np.int64)
    for d in range(len(poly) - 1, -1, -1): acc = (acc * xe + poly[d]) % p
    if not np.array_equal(acc, ve): return None
    return {d + lo: int(c) for d, c in enumerate(poly) if c}

def residue_agrees(p, q_pts, values, residue):
    """The residue dict e -> c, as a Laurent polynomial mod p, takes the value values[i] at q_pts[i] for every i."""
    return all(sum(c * pow(int(q), e % (p - 1), p) for e, c in residue.items()) % p == int(v) % p
               for q, v in zip(q_pts, values))

def crt_lift(residues, primes):
    from functools import reduce
    Mtot = reduce(lambda x, y: x * y, primes)
    out = {}
    exps = set().union(*[set(r) for r in residues])
    cof = [(Mtot // pi) * pow(Mtot // pi, pi - 2, pi) for pi in primes]   # per prime, not per exponent
    for e in exps:
        x = 0
        for r, c in zip(residues, cof):
            x += r.get(e, 0) * c
        x %= Mtot
        if x > Mtot // 2: x -= Mtot
        if x: out[e] = x
    return out

def lift_reduces(P, residues, primes, lo, hi):
    """The lifted Q (dict e -> integer) against the per-prime residues it came from: every exponent lies in [lo, hi]
    (Lean's hQ), |2 Q_e| < prod(primes) (hQc), and every coefficient -- the absent (zero) ones included -- reduces mod
    each prime to that prime's residue.  With the per-prime all-points check this gives `hval` for Q itself, so no
    equivalence between crt_lift and Lean's crtPair / symLift is needed."""
    from functools import reduce
    M = reduce(lambda x, y: x * y, primes, 1)
    if any(not lo <= e <= hi or abs(2 * c) >= M for e, c in P.items()): return False
    for r, pi in zip(residues, primes):
        if any(not lo <= e <= hi for e in r): return False
        if any((P.get(e, 0) - r.get(e, 0)) % pi for e in range(lo, hi + 1)): return False
    return len(residues) == len(primes)

def generic_K(N, b=3):
    """Order of the point filter: no accepted point has q^k = 1 (equivalently [k] = 0, given a^4 != 1) for k <= K.
    b is the number of bridges of the closure the engine evaluates: 3 for the 3-strand Markov closure (the default,
    and the order used before b was an argument), 2 for the 4-plat and for a 2-strand Markov closure, m // 2 for a
    2b-plat on m strands (closure_bridges).
    3N+3 is the historical filter; 4n+2 (n = N-1) is where the engine's own factorial table reaches on 3 strands and
    6-plats (tet_batch: L = max b_j + 2 <= 4n+2), so a zero there could only crash the batched inversion; (b+1)n+2 is
    the largest [k] plat_closure_general touches on 2b strands for n >= 3 (measured for b = 2..6: its 6j families
    need tetrahedra with b_j up to (b+1)n, and tet_batch builds the factorial table two further; for n <= 2 it touches
    less).  For b <= 3 the third term never exceeds the other two, so the 3-strand, 4-plat and 6-plat filters are the
    ones used before b was an argument, point for point.  All three contain Lean's EngineGeneric order 3n+1
    (lean_generic_K).  It also contains the order of Lean's plat engine genericity EngineGenericP A b n, platGenOrder
    b n = b n + 1 (Engine/Plat/Algorithm.lean: the largest [k] among EngineP's divisors; lean_generic_K(n, b)), since
    (b+1)n+2 > b n + 1: every point this filter admits satisfies the hypothesis hgood of pipeline_sound_sharpM, and
    --certify asserts generic_K(N, b) >= platGenOrder b n for the run at hand.  Keep it so: never lower it below
    platGenOrder."""
    n = N - 1
    return max(3 * N + 3, 4 * n + 2, (b + 1) * n + 2)

def closure_bridges(route, m):
    """The number of bridges b of the closure the engine evaluates, for generic_K: route 'plat' is the 4-plat (b = 2),
    'plat2b' a 2b-plat on m = 2b strands, 'markov' an m-strand Markov closure, which is the plat closure of the same
    word on 2m strands with nested cups and caps (b = m: 3 for the 3-strand engine; every other m is evaluated as that
    nested plat, closure_values)."""
    if route == 'plat': return 2
    if route == 'plat2b': return m // 2
    return m

def small_divisors(m, K):
    """Divisors d of m with 1 <= d <= K."""
    return [d for d in range(1, min(K, m) + 1) if m % d == 0]

def points_for_prime(pi, N, count, seed, K=None, b=3):
    """count Kauffman points a of GF(pi) with distinct q = a^-4, a^4 != 1 and q^k != 1 for 1 <= k <= K (default
    generic_K(N, b), b the bridges of the closure evaluated: closure_bridges).  The test runs over the divisors
    d <= K of pi - 1 only: if q^k = 1 for some k <= K then d = ord(q) divides pi - 1 and d <= k, so checking q^d != 1
    for those d is exactly the condition, and the accepted points (hence the RNG stream) are those of the plain loop
    over k."""
    if K is None: K = generic_K(N, b)
    divs = small_divisors(pi - 1, K)
    rng = random.Random(seed * 1000003 + pi)
    pts = []; qs = set()
    while len(pts) < count:
        a = rng.randrange(2, pi - 1)
        q = pow(a, pi - 1 - 4, pi)
        if q in qs or pow(a, 4, pi) == 1: continue
        if any(pow(q, d, pi) == 1 for d in divs): continue
        qs.add(q); pts.append(a)
    return pts

def closure_writhe(word, route, pres=None):
    """The writhe the framing correction uses: the plat writhe for 4-plats, the presentation's for 2b-plats."""
    w = (pres or {}).get('writhe') if pres else None
    if w is None: w = plat_writhe(word) if route == 'plat' else sum(1 if l > 0 else -1 for l in word)
    return w

def residue_values(word, m, n_colour, route, pi, count, seed, chunk, fast, pres):
    """(q points, values of P = J/[N]) at count accepted points of GF(pi)."""
    N = n_colour + 1
    w = closure_writhe(word, route, pres)
    pts = points_for_prime(pi, N, count, seed, b=closure_bridges(route, m))
    Pvals = []; q_pts = []
    for s in range(0, len(pts), chunk):
        mp = ModPoints(pi, pts[s:s + chunk])
        val = closure_values(mp, word, m, route, n_colour, pres, fast)
        J = mp.mul(val, mp.apow(-w * n_colour * (n_colour + 2)))
        if (n_colour * (w + 1)) % 2: J = mp.neg(J)
        P = mp.mul(J, mp.inv(mp.qint(N)))
        Pvals += [int(v) for v in P]; q_pts += [pow(int(a), pi - 1 - 4, pi) for a in mp.a]
    return q_pts, Pvals

def residue_for_prime(args):
    """P = J/[N] mod p as a dict e -> coefficient, or None if the interpolation window is too small (or, with
    check_all, if the interpolant misses any sampled value)."""
    word, m, n_colour, route, pi, lo, hi, extra, seed, chunk, fast = args[:11]
    pres = args[11] if len(args) > 11 else None
    check_all = args[12] if len(args) > 12 else False
    q_pts, Pvals = residue_values(word, m, n_colour, route, pi, hi - lo + 1 + extra, seed, chunk, fast, pres)
    return interpolate_window(pi, q_pts, Pvals, lo, hi, check_all=check_all)

def coloured_jones_mod(word, m, n_colour, route, primes, lo, hi, extra=8, seed=1, chunk=4096, jobs=1, fast=True, pres=None,
                       cert_bound=None, check_all=False):
    """P = J/[N] with N = n_colour+1, as integer Laurent polynomial in q via CRT; returns (dict, nprimes) or None.
    Stop rule: two successive CRT lifts agree (heuristic).  With cert_bound = B every prime of `primes` is used and
    their product must exceed 2B (Lean's hM), else None.  With check_all each per-prime interpolant is checked at all
    its points and the lift against every residue (lift_reduces); a failed lift check raises."""
    from functools import reduce
    residues = []
    def stable():
        if len(residues) < 2: return None
        a = crt_lift(residues[:-1], primes[:len(residues) - 1]); b = crt_lift(residues, primes[:len(residues)])
        return b if a == b else None
    todo = list(primes)
    while todo:
        batch = todo[:max(1, jobs)]; todo = todo[len(batch):]
        argl = [(word, m, n_colour, route, pi, lo, hi, extra, seed, chunk, fast, pres, check_all) for pi in batch]
        if len(batch) > 1:
            import multiprocessing as mproc
            from concurrent.futures import ProcessPoolExecutor
            # a Pool worker that is killed never returns and never raises; this reports instead of hanging
            with ProcessPoolExecutor(len(batch), mp_context=mproc.get_context('fork')) as ex:
                res = list(ex.map(residue_for_prime, argl))
        else:
            res = [residue_for_prime(a) for a in argl]
        for r in res:
            if r is None: return None
            residues.append(r)
            if cert_bound is None:
                s = stable()
                if s is not None: return s, len(residues)
    used = list(primes[:len(residues)])
    if cert_bound is not None and reduce(lambda x, y: x * y, used, 1) <= 2 * cert_bound: return None
    P = crt_lift(residues, used)
    if check_all and not lift_reduces(P, residues, used, lo, hi):
        raise RuntimeError("the CRT lift does not reduce to the per-prime residues")
    return P, len(residues)

def degree_bound(N, crossings):
    """Le, Prop. 2.1: breadth of J_K(N) in A is at most 2k(N-1)^2 + 2(N-1)(k+2) for a k-crossing diagram;
    in q = A^-4 a quarter of it; window [-E, E] with E = full breadth plus a margin."""
    k = crossings
    return (2 * k * (N - 1) ** 2 + 2 * (N - 1) * (k + 2)) // 4 + N + 2

# ----------------------------------------------------------------------------------------------
# Windows, genericity and the run certificate.  Lean's scope: route markov, a knot word -- on 3 strands the 3-strand
# engine (lean/JonesRec/Recon/KnotMerge.lean: IsKnotWord), on any other m (or 3 with --nested) the nested plat
# (TL/KLJonesM.lean: Valid, IsKnotWordM; see below) -- and the plat routes, a plat knot with the plat parity (see the
# plat block further down).  The functions below mirror Lean definitions:
#   crude_window_q    jonesRadius (Recon/JonesBound.lean), carried to q = A^-4 by the q-variable fact
#   le_window_a / _q  Le's degree bound with its centre (leLoA, leHiA, qLo, qHi: Recon/LeWindow.lean, proved)
#   lean_generic_K    EngineGeneric (Recon/Pipeline.lean): [k] != 0 for 1 <= k <= 3n+1
#   lean_coeff_bound  jonesCoeffBound (crude: Recon/JonesBound.lean) and jonesCoeffBoundLin (lin: the linear-exponent
#                     bound, Recon/CoeffLin.lean), both proved
# With m (strands) or b (bridges) they mirror the m-strand definitions: jonesRadiusM, platGenOrder, jonesCoeffBoundCrudeM,
# jonesCoeffBoundLinM, and le_window_m mirrors leLoM / leHiM (Recon/Le/BandM.lean); skein/test_mstrand.py compares
# those with Lean on the fixed inputs of lean/JonesRec/Recon/CheckMStrand.lean.
# skein/test_sharp.py compares them with Lean on fixed inputs (lean/JonesRec/Recon/CheckSharp.lean), and --certify
# re-checks the values it uses for the word at hand in Lean (lean_check_run).  A run is certified only on a pair
# (window kind, bound level) listed in CERT_THEOREMS, the Lean theorem whose hypotheses the run meets: --certify uses
# Le's window and the linear-exponent bound, the hypotheses of pipeline_sound_sharp.  The older pairs stay proved
# (pipeline_sound_q_le: Le's window, crude bound; pipeline_sound_q_crude: crude window, crude bound).
#
# Any other number of strands m = k + 1 (and m = 3 with --nested): the Markov closure is evaluated as the nested
# 2m-plat Plat.ofBraid m w on the sparse plat engine with the direct 6j families -- the algorithm Lean's EngineP.jones
# writes out (Engine/Plat/Algorithm.lean; skein/test_lean_engine.py compares the two) -- and a run is certified on the
# m-strand theorems of CERT_THEOREMS_M (Recon/SharpSoundM.lean, Recon/Le/WindowM.lean, Recon/MStrand/QSound.lean):
# scope IsKnotWordM k w (and Valid k w), Le's window [qLoM, qHiM], the bound jonesCoeffBoundLinM = (n+1)^k 3^(n|w|),
# points with EngineGenericP g m n ([j] != 0 for j <= platGenOrder m n = m n + 1).

CERT_THEOREMS = {('le', 'lin'): 'pipeline_sound_sharp',       # (window kind, bound level) Lean has proved -> the
                 ('le', 'crude'): 'pipeline_sound_q_le',      # theorem a run on them instantiates
                 ('crude', 'crude'): 'pipeline_sound_q_crude'}
CERT_THEOREMS_M = {('le', 'lin'): 'pipeline_sound_sharpM',   # the same on m strands (nested plats, EngineP)
                   ('le', 'crude'): 'pipeline_sound_q_leM',
                   ('crude', 'crude'): 'pipeline_sound_q_crudeM'}
CERT_KIND = 'le'                                       # the window --certify interpolates on
CERT_BOUND_LEVEL = 'lin'                               # the coefficient bound --certify uses
LE_FAILURE_RAISES = True                               # in scope: a failed interpolation on Le's (proved) window raises
                                                       # (True) or warns loudly and widens, recorded uncertified (False)

def word_perm3(word):
    """The permutation of a 3-braid word (letter +-k swaps positions k, k+1), as the image tuple of (0, 1, 2)."""
    pos = [0, 1, 2]
    for l in word:
        k = abs(l) - 1; pos[k], pos[k + 1] = pos[k + 1], pos[k]
    return tuple(pos)

def is_knot_word3(word):
    """Lean's IsKnotWord on the words the engine takes: letters in {+-1, +-2} and a fixed-point-free permutation (the
    closure has one component).  Lean reads any other letter as sigma_1; such words are not in scope here."""
    return all(l in (1, -1, 2, -2) for l in word) and all(v != i for i, v in enumerate(word_perm3(word)))

def state_circles(word, m, route, allA, bottom=None, top=None):
    """Circles of the all-A (allA) or all-B state of the closure actually evaluated: the Markov closure of the m-braid
    for route markov, the plat closure (cups `bottom` below the word, caps `top` above it, default (1,2)(3,4)...) for
    the plat routes.  The A-smoothing of a positive letter is the identity and of a negative letter the cup-cap e_k
    (a positive letter is A*1 + A^-1*e); all-B is the opposite.  Union-find on strand segments."""
    L = len(word)
    plat = route in ('plat', 'plat2b')
    if L == 0 and not plat: return m
    parent = {}
    def f(x):
        while parent.setdefault(x, x) != x: parent[x] = parent[parent[x]]; x = parent[x]
        return x
    def u(x, y): parent[f(x)] = f(y)
    nxt = (lambda t: t + 1) if plat else (lambda t: (t + 1) % L)
    if plat:
        std = [(2 * i + 1, 2 * i + 2) for i in range(m // 2)]
        for a, b in (bottom or std): u((0, a), (0, b))
        for a, b in (top or std): u((L, a), (L, b))
    for t, l in enumerate(word):
        k = abs(l)
        if (l > 0) == allA:
            for i in range(1, m + 1): u((t, i), (nxt(t), i))
        else:
            u((t, k), (t, k + 1)); u((nxt(t), k), (nxt(t), k + 1))
            for i in range(1, m + 1):
                if i not in (k, k + 1): u((t, i), (nxt(t), i))
    for t in range(L + 1 if plat else L):
        for i in range(1, m + 1): f((t, i))
    return len({f(x) for x in list(parent)})

def le_window_a(word, m, route, n, wr, bottom=None, top=None):
    """Le's degree bound with its centre, for jonesPoly w n (variable A, unknot = 1, framing included), k = |w|:
    hi = k n^2 + 2n(sA - 1) - wr(n^2 + 2n),  lo = -k n^2 - 2n(sB - 1) - wr(n^2 + 2n); returns (lo, hi)."""
    k = len(word); f = wr * (n * n + 2 * n)
    sA = state_circles(word, m, route, True, bottom, top); sB = state_circles(word, m, route, False, bottom, top)
    return -k * n * n - 2 * n * (sB - 1) - f, k * n * n + 2 * n * (sA - 1) - f

def first_window_a(word, m, route, n, wr, bottom=None, top=None):
    """The A-window a run interpolates on first (Le's centred window of the closure actually evaluated): le_window_a
    for the 3-strand Markov closure and for plats, le_window_m (the nested plat's circle counts, Lean's leLoM / leHiM)
    for a Markov closure on m != 3 strands."""
    if route == 'markov' and m != 3: return le_window_m(word, m, n, wr)
    return le_window_a(word, m, route, n, wr, bottom, top)

def presentation_record(word, m, route, pres=None):
    """The diagram a run evaluates, as recorded at the top of an --out file: kind 'markov' (m strands; for m != 3 the
    nested 2m-plat of markov_to_plat) or 'plat' (2b strands, with its cups and caps), the writhe used, whether it is a
    knot, the number of bridges b of the closure evaluated.  Informational: the resume rule compares word, strands,
    route and plat only."""
    if route == 'markov':
        rec = {'kind': 'markov', 'strands': m, 'word': list(word), 'writhe': sum(1 if l > 0 else -1 for l in word),
               'knot': is_knot_word_m(word, m), 'bridges': closure_bridges(route, m)}
        if markov_nested(m, pres): rec.update(L=2 * m, bottom=nested_pairing(m), top=nested_pairing(m), source='markov_to_plat (nested)')
        return rec
    bot = (pres or {}).get('bottom') or [[1, 2], [3, 4]]; top = (pres or {}).get('top') or [[1, 2], [3, 4]]
    L = 4 if route == 'plat' else m
    rec = {'kind': 'plat', 'L': L, 'word': list(word), 'bottom': bot, 'top': top, 'writhe': closure_writhe(word, route, pres),
           'knot': is_plat_knot(word, bot, top, L), 'bridges': closure_bridges(route, m),
           'source': 'two-bridge (4-plat)' if route == 'plat' else 'plat2b'}
    if rec['knot']:     # the plat data of Lean's Engine/Plat/Data.lean, and the circle counts of Le's window
        rec.update(writhe_walk=plat_writhe_general(word, bot, top, L), anti=plat_anti(word, bot, top, L),
                   loops_bt=loops_bt(bot, top, L), sA=plat_sA(word, bot, top, L), sB=plat_sB(word, bot, top, L),
                   eword=len(plat_eword(bot, top, L)))
    return rec

def le_window_q(loA, hiA):
    """An A-window in q = A^-4 (A-exponent e <-> q-exponent -e/4): [ceil(-hi/4), floor(-lo/4)] (Lean's qLo, qHi;
    Int `/` by 4 is floor, as Python's //)."""
    return -(hiA // 4), (-loA) // 4

def crude_window_q(word, n, m=3):
    """Lean's jonesRadius R = (n^2 + 2n)|wr| + 3|w|n^2 + 8n (jonesPoly w n lies in [-R, R] in A), in q: [-(R/4), R/4].
    On m = k + 1 strands it is jonesRadiusM k w n = (n^2 + 2n)|wr| + 3|w|n^2 + 4kn (Recon/MStrand/Bound.lean), which
    is jonesRadius at m = 3."""
    wr = sum(1 if l > 0 else -1 for l in word)
    R = (n * n + 2 * n) * abs(wr) + 3 * (len(word) * n * n) + 4 * (m - 1) * n
    return -(R // 4), R // 4

def lean_generic_K(n, b=3):
    """Lean's EngineGeneric A n: [k] != 0 for 1 <= k <= 3n + 1 (the engine's own denominators).  With b, the plat
    engine's EngineGenericP A b n: [k] != 0 for 1 <= k <= platGenOrder b n = b n + 1 (Engine/Plat/Algorithm.lean; an
    m-strand Markov closure is the nested plat with b = m), which is EngineGeneric's order at b = 3."""
    return b * n + 1

def lean_coeff_bound(word, n, level='crude', m=3):
    """Lean's bound on every coefficient of jonesPoly w n: 'crude' = jonesCoeffBound = 3^(|w| n^2) 16^n (proved),
    'lin' = jonesCoeffBoundLin = (n+1)^2 3^(n|w|) (proved for knot words, CoeffLin.lean).  On m = k + 1 strands, of
    jonesPolyM k w n: 'crude' = jonesCoeffBoundCrudeM = 3^(|w| n^2) 4^(k n) (Recon/MStrand/Bound.lean), 'lin' =
    jonesCoeffBoundLinM = (n+1)^k 3^(n|w|) (Recon/CoeffLinM.lean, knot words); both are the 3-strand bounds at m = 3."""
    k = len(word)
    if level == 'crude': return 3 ** (k * n * n) * 4 ** ((m - 1) * n)
    if level == 'lin': return (n + 1) ** (m - 1) * 3 ** (n * k)
    raise ValueError(level)

def cert_theorems(nested=False, plat=False):
    """The (window kind, bound level) -> theorem table of the 3-strand engine (CERT_THEOREMS), nested of the m-strand
    Markov closure on the plat engine (CERT_THEOREMS_M), plat of the plat routes (CERT_THEOREMS_P, less its sharp 'lin'
    entries when Recon/SharpSoundP.lean is missing: plat_sharp_available)."""
    if plat:
        return CERT_THEOREMS_P if plat_sharp_available() else {k: v for k, v in CERT_THEOREMS_P.items() if k[1] != 'lin'}
    return CERT_THEOREMS_M if nested else CERT_THEOREMS

def cert_level(kind, nested=False, plat=False):
    """The bound level a certified run on window kind `kind` uses: CERT_BOUND_LEVEL when Lean has a theorem for that
    pair (CERT_THEOREMS, CERT_THEOREMS_M when nested, CERT_THEOREMS_P when plat), else a level it has one for (the
    crude window has only the crude bound; on the plat routes the sharp bound when Recon/SharpSoundP.lean is present,
    stage C2, else the crude one, stage C1)."""
    T = cert_theorems(nested, plat)
    if (kind, CERT_BOUND_LEVEL) in T: return CERT_BOUND_LEVEL
    return next((lv for k, lv in T if k == kind), CERT_BOUND_LEVEL)

def cert_theorem(kind, level=None, nested=False, plat=False):
    """The Lean theorem a certified run on window kind `kind` with bound level `level` (default cert_level(kind))
    instantiates, or None if Lean has none; nested: the m-strand theorem (CERT_THEOREMS_M); plat: the plat theorem
    (CERT_THEOREMS_P: pipeline_sound_sharpP for --certify, pipeline_sound_q_leP on the fallback)."""
    return cert_theorems(nested, plat).get((kind, level or cert_level(kind, nested, plat)))

def is_prime32(p):
    """Deterministic Miller-Rabin for p < 2^32 (bases 2, 7, 61)."""
    if p < 2: return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 61):
        if p % sp == 0: return p == sp
    d, s = p - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 7, 61):
        x = pow(a, d, p)
        if x in (1, p - 1): continue
        for _ in range(s - 1):
            x = x * x % p
            if x == p - 1: break
        else: return False
    return True

_CERT_PRIMES = list(PRIMES)
def cert_primes(count):
    """The certification primes: PRIMES, then the primes below min(PRIMES) in decreasing order (all 31-bit, distinct,
    the same list on every host)."""
    p = _CERT_PRIMES[-1] - 2 if len(_CERT_PRIMES) > len(PRIMES) else min(PRIMES) - 2
    while len(_CERT_PRIMES) < count:
        if is_prime32(p): _CERT_PRIMES.append(p)
        p -= 2
    return _CERT_PRIMES[:count]

def primes_needed(B, primes):
    """Least t with prod(primes[:t]) > 2B, or None if the list is too short."""
    M = 1
    for t, p in enumerate(primes):
        M *= p
        if M > 2 * B: return t + 1
    return None

def cert_primes_for(B):
    """The shortest prefix of cert_primes whose product exceeds 2B (Lean's hM)."""
    count = max(2, (2 * B).bit_length() // 30 + 2)
    while primes_needed(B, cert_primes(count)) is None: count += 16
    return cert_primes(primes_needed(B, cert_primes(count)))

def engine_switches(slow=False):
    """The engine paths this process takes (recorded with every run)."""
    return {'backend': MJ_BACKEND, 'sixj': 'fast' if SIXJ_FAST else 'slow', 'closures': 'slow' if slow else 'fast'}

def engine_pinned(slow=False, nested=False, plat=False):
    """plat (the plat routes 'plat' and 'plat2b'): the numpy backend and the engine mirror (ENGINE_MIRROR, which runs
    every plat, the 4-plat included, on the sparse engine with the direct 6j families: EngineP's algorithm, which
    skein/test_lean_engine.py compares with EngineP.jones); plat_closure_fast is not the engine Lean's EngineP writes.
    This is the engine condition of a certified plat run (CERT_THEOREMS_P).
    The paths a certified run may take: the numpy backend with the fast 6j builder and the fast closures, the ones
    skein/test_lean_engine.py compares with Lean's Engine -- at p = 65537 on one point, and through residue_values as
    --certify calls it at 31-bit certification primes on full batches (Karatsuba matmul_mod, batched inv_vec).
    nested (an m-strand Markov closure on the plat engine): the numpy backend and the sparse plat engine with the
    direct 6j families (MJ_PLAT_SIXJ = direct, which plat_closure runs on the sparse engine), the algorithm of Lean's
    EngineP.jones that skein/test_lean_engine.py compares with it (dense, sparse direct and sparse recurrence against
    EngineP at certification points and at points of order platGenOrder - 1, platGenOrder, platGenOrder + 1); the
    recurrence families (the default MJ_PLAT_SIXJ = fast) are not the ones Lean writes, and are refused."""
    if plat: return MJ_BACKEND == 'numpy' and ENGINE_MIRROR and not slow
    if nested: return MJ_BACKEND == 'numpy' and PLAT_SIXJ == 'direct' and not slow
    return MJ_BACKEND == 'numpy' and SIXJ_FAST and not slow

def certificate(word, m, route, n, window_kind, generic_K, primes_used, hval=False, engine_ok=False, level=None,
                nested=False, pres=None):
    """The hypotheses of the Lean theorem a run instantiates, checked: (ok, conditions).  level = the bound level
    (default cert_level(window_kind)); scope = IsKnotWord on the markov route with 3 strands; window = Lean has a
    theorem for (window kind, level) (CERT_THEOREMS); generic = the filter order contains EngineGeneric's 3n+1;
    primes = distinct primes (Miller-Rabin; Nat.Prime is for Lean to re-check); modulus = prod > 2B for the proved
    bound B of that level; hval = the interpolants were checked at every point and the lift against every residue;
    engine = the pinned engine paths.
    nested: the m-strand theorems (CERT_THEOREMS_M, pipeline_sound_sharpM for --certify) on the nested 2m-plat: scope =
    the markov route, m >= 2 and IsKnotWordM (Valid and one m-cycle: is_knot_word_m); generic = the filter order
    contains platGenOrder m n = m n + 1 (EngineGenericP); modulus = prod > 2B for B = lean_coeff_bound(word, n, level,
    m); engine = engine_pinned(nested=True).  m = 1 (the empty word, whose 2-plat the Python special-cases) is out of
    scope.
    The plat routes ('plat', 'plat2b'; pres carries the pairings and the writhe of 'plat2b'): the plat theorems
    (CERT_THEOREMS_P, pipeline_sound_sharpP for --certify; pipeline_sound_q_leP on the stage-C1 fallback): scope =
    plat_scope (IsPlatKnot and PlatParity), b >= 2 (the 2-plat is special-cased in the Python, as m = 1 is) and the
    writhe the run's framing uses is the orientation walk's (Lean's platWrithe, which EngineP.jones uses); generic =
    the filter order contains platGenOrder b n = b n + 1 (EngineGenericP); modulus = prod > 2B for B =
    lean_coeff_bound_p of the level (jonesCoeffBoundLinP for 'lin', jonesCoeffBoundCrudeP for 'crude');
    engine = engine_pinned(plat=True)."""
    from functools import reduce
    plat = route in ('plat', 'plat2b')
    M = reduce(lambda x, y: x * y, primes_used, 1); level = level or cert_level(window_kind, nested, plat)
    if plat:
        bo, to, L = plat_pairings(word, m, route, pres)
        scope = L >= 4 and is_plat(word, bo, to, L) and plat_scope(word, bo, to, L) and \
            closure_writhe(word, route, pres) == plat_writhe_general(word, bo, to, L)
        order = lean_generic_K(n, L // 2)
        B = lean_coeff_bound_p(word, bo, to, L, n, level) if scope else None
    elif nested:
        scope = route == 'markov' and m >= 2 and is_knot_word_m(word, m)
        order, B = lean_generic_K(n, m), lean_coeff_bound(word, n, level, m)
    else:
        scope = route == 'markov' and m == 3 and is_knot_word3(word)
        order, B = lean_generic_K(n), lean_coeff_bound(word, n, level)
    conds = {'scope': scope,
             'window': (window_kind, level) in cert_theorems(nested and not plat, plat),
             'generic': generic_K is not None and generic_K >= order,
             'primes': len(primes_used) > 0 and len(set(primes_used)) == len(primes_used) and all(is_prime32(p) for p in primes_used),
             'modulus': B is not None and M > 2 * B,
             'hval': bool(hval), 'engine': bool(engine_ok)}
    return all(conds.values()), conds

def certify_window(word, n, kind=None, m=None):
    """(lo, hi) of the window --certify interpolates on, for the 3-strand knot word `word` at colour n: kind 'le' is
    Le's centred q-window [qLo w n, qHi w n] (LeWindow.lean), 'crude' is [-(R/4), R/4] with R = jonesRadius w n.
    With m (a knot word on m strands, evaluated as the nested plat): 'le' is [qLoM k w n, qHiM k w n]
    (Recon/Le/WindowM.lean; le_window_m), 'crude' is [-(R/4), R/4] with R = jonesRadiusM k w n, k = m - 1."""
    kind = kind or CERT_KIND
    if m is not None:
        if kind == 'le': return le_window_q(*le_window_m(word, m, n))
        if kind == 'crude': return crude_window_q(word, n, m)
        raise ValueError(kind)
    if kind == 'le': return le_window_q(*le_window_a(word, 3, 'markov', n, closure_writhe(word, 'markov')))
    if kind == 'crude': return crude_window_q(word, n)
    raise ValueError(kind)

# Plats: plat closures on L = 2b strands with any non-crossing cups and caps (routes 'plat', the two-bridge 4-plat of
# --bridge, and 'plat2b', a spherogram 2b-plat of --plat2b or explicit pairings of --plat).  Lean's EngineP
# (Engine/Plat/Algorithm.lean) is the plat engine, proved to compute the Kauffman-Lins plat invariant
# (TL/KLJonesP.lean: jonesP_eq_klJonesP_of_qint) at every EngineGenericP point (Recon/Plat/EvalEngine.lean:
# jonesP_eq_eval_engine); the polynomial is jonesPolyP, in q = A^-4 jonesQP (Recon/Plat/QVariable.lean, under the plat
# parity PlatParity of Recon/Plat/Twist.lean), Le's band with its centre is proved for plats (Recon/Le/BandP.lean,
# Recon/Le/WindowP.lean), and so are the crude coefficient bound (Recon/Plat/Bound.lean) and the sharp one
# (Recon/CoeffLinP.lean).  Recon/SharpSoundP.lean assembles them: a plat run is certified at stage C2 on
# pipeline_sound_sharpP -- a plat knot (IsPlatKnot P) with the plat parity (PlatParity P, a hypothesis the per-run Lean
# check decides, since that every plat knot has it is not proved), Le's q-window [qLoP P n, qHiP P n], the sharp bound
# jonesCoeffBoundLinP P n = (n+1)^(b-1) 3^(n|w|), points with EngineGenericP g b n ([j] != 0 for j <= platGenOrder b n
# = b n + 1), the engine mirror (the sparse plat engine with the direct 6j families).  The sharp bound has about
# n |w| log2(3) + (b-1) log2(n+1) bits where the crude one has |w| n^2 log2(3), so a certified plat run takes about the
# primes of a braid run under the linear bound (4_1 as a 4-plat: 2, 5, 7 primes at N = 10, 20, 30, against 19, 79,
# 180 with the crude bound).  Stage C1 (pipeline_sound_q_leP, Recon/Plat/QSound.lean: the same window with the crude
# bound) stays as the fallback, taken only when Recon/SharpSoundP.lean is missing from the checkout
# (plat_sharp_available); the run records it (cert_bound_level, cert_fallback).  The mirrors:
#   plat_sA / plat_sB  platSA / platSB (Recon/Le/StatesP.lean): circles of the all-A / all-B state of the plat closure
#   le_window_p        leLoP / leHiP (Recon/Le/BandP.lean); le_window_q of it is qLoP / qHiP (Recon/Le/WindowP.lean)
#   plat_radius        jonesRadiusP = (n^2 + 2n)|wr| + 3|w|n^2 + 2n|Eword| + 4(L-1)n (Recon/Plat/Bound.lean)
#   lean_coeff_bound_p 'crude' jonesCoeffBoundCrudeP = 3^(|w| n^2) 2^(n |Eword|) 4^((L-1) n) (proved, Plat/Bound.lean),
#                      'lin' jonesCoeffBoundLinP = (n+1)^(b-1) 3^(n|w|) (proved for plat knots, CoeffLinP.lean)
#   lean_generic_K(n, b)  platGenOrder b n (EngineGenericP)
#   is_plat, plat_scope, plat_parity_lean  IsPlat, IsPlatKnot and PlatParity (Engine/Plat/Data.lean, Plat/Twist.lean)
# The crude radius and bound are those of the trace-closure word beta ++ Eword on L - 1 cut cables (plat_eword): a
# crossing costs (3n^2, 3^(n^2)), a cabled cup-cap e_j costs (2n, 2^n) (it closes up to n loops), each closed strand
# (4, 4).  A 4-plat with the standard cups (|Eword| = 2, 3 cut cables) pays 16n where a 3-braid pays 8n.

CERT_THEOREMS_P = {('le', 'lin'): 'pipeline_sound_sharpP',        # (window kind, bound level) -> the plat theorem:
                   ('le', 'crude'): 'pipeline_sound_q_leP',        # stage C2 (Recon/SharpSoundP.lean), C1 and C0
                   ('crude', 'crude'): 'pipeline_sound_q_crudeP'}  # (Recon/Plat/QSound.lean)
PLAT_SHARP_SOURCE = ('JonesRec', 'Recon', 'SharpSoundP.lean')      # under lean/: the module of stage C2

def plat_sharp_available():
    """Whether stage C2 for plats is in this checkout: lean/JonesRec/Recon/SharpSoundP.lean (pipeline_sound_sharpP,
    with jonesCoeffBoundLinP of Recon/CoeffLinP.lean).  Without it the plat table is CERT_THEOREMS_P less its sharp
    ('lin') entries, so --certify on a plat falls back to stage C1 (pipeline_sound_q_leP, the crude bound), recorded
    with each colour.  Whether the module builds is left to the per-run Lean check (lean_library_fresh): a module that
    is present but broken leaves the run uncertified, it does not fall back."""
    ldir = _os.path.join(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), 'lean')
    return _os.path.isfile(_os.path.join(ldir, *PLAT_SHARP_SOURCE))

def plat_pairings(word, m, route, pres=None):
    """(bottom, top, L) of the plat a plat route evaluates: the 4-plat's standard (1,2)(3,4) for route 'plat', the
    presentation's pairings on m strands for 'plat2b'."""
    if route == 'plat': return STD4, STD4, 4
    if route == 'plat2b': return (pres or {}).get('bottom'), (pres or {}).get('top'), m
    raise ValueError("not a plat route: %s" % route)

def plat_sA(word, bottom, top, L, allA=True):
    """Lean's platSA (allA) / platSB (Recon/Le/StatesP.lean): circles of the all-A / all-B state of the plat closure
    with cups `bottom` and caps `top` on L strands."""
    return state_circles(word, L, 'plat2b', allA, bottom, top)

def plat_sB(word, bottom, top, L):
    return plat_sA(word, bottom, top, L, False)

def le_window_p(word, bottom, top, L, n, wr=None):
    """Lean's (leLoP, leHiP) (Recon/Le/BandP.lean: jonesPolyP_supportedIn_le, proved for every IsPlat plat): Le's
    centred A-window of the plat, k = |w|, wr = platWrithe (plat_writhe_general):
    hi = k n^2 + 2n(platSA - 1) - wr(n^2 + 2n), lo = -k n^2 - 2n(platSB - 1) - wr(n^2 + 2n).  It is le_window_a on the
    plat routes."""
    if wr is None: wr = plat_writhe_general(word, bottom, top, L)
    k = len(word); f = wr * (n * n + 2 * n)
    return (-k * n * n - 2 * n * (plat_sB(word, bottom, top, L) - 1) - f,
            k * n * n + 2 * n * (plat_sA(word, bottom, top, L) - 1) - f)

def plat_radius(word, bottom, top, L, n, wr=None):
    """Lean's jonesRadiusP (Recon/Plat/Bound.lean), the crude A-radius of the plat with the cup-cap letters' cost (see
    above): R = (n^2 + 2n)|wr| + 3|w| n^2 + 4(L-1)n + 2n|Eword|."""
    if wr is None: wr = plat_writhe_general(word, bottom, top, L)
    return (n * n + 2 * n) * abs(wr) + 3 * len(word) * n * n + 4 * (L - 1) * n + 2 * n * len(plat_eword(bottom, top, L))

def crude_window_p(word, bottom, top, L, n, wr=None):
    """[-(R/4), R/4] in q for R = plat_radius (Lean's jonesRadiusP): the q-window of pipeline_sound_q_crudeP (stage C0)."""
    R = plat_radius(word, bottom, top, L, n, wr)
    return -(R // 4), R // 4

def lean_coeff_bound_p(word, bottom, top, L, n, level='crude'):
    """A bound on every coefficient of the plat's J/[N]: 'crude' = 3^(|w| n^2) 4^((L-1) n) 2^(n |Eword|), Lean's
    jonesCoeffBoundCrudeP (Recon/Plat/Bound.lean: abs_coeff_jonesPolyP_le, proved for every plat; the stage-C1
    fallback), 'lin' = (n+1)^(b-1) 3^(n|w|), b = L/2, Lean's jonesCoeffBoundLinP P n = (n + 1) ^ (P.b - 1) *
    3 ^ (n * P.word.length) (Recon/CoeffLinP.lean: abs_coeff_jonesPolyP_le_lin, proved for plat knots; the bound
    certified plat runs use, stage C2)."""
    k = len(word)
    if level == 'crude': return 3 ** (k * n * n) * 4 ** ((L - 1) * n) * 2 ** (n * len(plat_eword(bottom, top, L)))
    if level == 'lin': return (n + 1) ** (L // 2 - 1) * 3 ** (n * k)
    raise ValueError(level)

def certify_window_p(word, bottom, top, L, n, kind=None, wr=None):
    """The q-window of a plat at colour n: 'le' = [qLoP, qHiP] (le_window_q of le_window_p; Recon/Le/WindowP.lean:
    jonesQP_supportedIn_le, proved for plat knots with the plat parity), the window --certify interpolates on and every
    plat run's first window; 'crude' = crude_window_p ([-(R/4), R/4], R = jonesRadiusP)."""
    kind = kind or CERT_KIND
    if kind == 'le': return le_window_q(*le_window_p(word, bottom, top, L, n, wr))
    if kind == 'crude': return crude_window_p(word, bottom, top, L, n, wr)
    raise ValueError(kind)

# The per-run Lean check.  pipeline_sound_sharp's hypotheses that are facts about the word, the colour and the primes
# -- IsKnotWord w, the window the Python used is [qLo w n, qHi w n], every prime is prime, the primes are distinct,
# 2 * jonesCoeffBoundLin w n < prod p -- are re-proved in Lean for the actual run, so the Python mirrors are not
# trusted for them.  (hs, hinj, hgood, hval, hQc are the runtime checks of the engine's points and values.)  The file
# imports SharpSound.lean and names the theorem each colour instantiates, so it also fails if that theorem is missing.
LEAN_BOUND_DEF = {'crude': 'jonesCoeffBound', 'lin': 'jonesCoeffBoundLin'}
LEAN_CHECK_IMPORTS = ('JonesRec.Recon.SharpSound', 'Mathlib.Tactic.NormNum.Prime')
# The m-strand check (a knot word on m = k + 1 strands, the nested plat): Valid k w and IsKnotWordM k w, the window
# [qLoM k w n, qHiM k w n] (or jonesRadiusM's), the primes, distinctness and 2 * jonesCoeffBoundLinM k w n < prod p,
# the last naming pipeline_sound_sharpM; the file imports SharpSoundM.lean.
LEAN_BOUND_DEF_M = {'crude': 'jonesCoeffBoundCrudeM', 'lin': 'jonesCoeffBoundLinM'}
LEAN_CHECK_IMPORTS_M = ('JonesRec.Recon.SharpSoundM', 'Mathlib.Tactic.NormNum.Prime')
# The plat check (routes 'plat', 'plat2b'; P = the plat <b, w, bottom, top>): IsPlatKnot P, PlatParity P (the
# hypothesis hpar, decided for this plat) and platWrithe P = the writhe the run's framing used, the window
# [qLoP P n, qHiP P n] (or jonesRadiusP's), the primes, distinctness and 2 * jonesCoeffBoundLinP P n < prod p, the
# last naming pipeline_sound_sharpP; the file imports Recon/SharpSoundP.lean.  On the stage-C1 fallback
# (plat_sharp_available false) the bound is jonesCoeffBoundCrudeP, the theorem pipeline_sound_q_leP and the import
# Recon/Plat/QSound.lean (LEAN_CHECK_IMPORTS_P_C1).
LEAN_BOUND_DEF_P = {'crude': 'jonesCoeffBoundCrudeP', 'lin': 'jonesCoeffBoundLinP'}
LEAN_CHECK_IMPORTS_P = ('JonesRec.Recon.SharpSoundP', 'Mathlib.Tactic.NormNum.Prime')
LEAN_CHECK_IMPORTS_P_C1 = ('JonesRec.Recon.Plat.QSound', 'Mathlib.Tactic.NormNum.Prime')

def lean_check_imports_p():
    """The imports of the plat check: Recon/SharpSoundP.lean (stage C2) when plat_sharp_available(), else
    Recon/Plat/QSound.lean (the stage-C1 fallback).  SharpSoundP.lean imports QSound.lean, so a crude-level case
    also checks under the first."""
    return LEAN_CHECK_IMPORTS_P if plat_sharp_available() else LEAN_CHECK_IMPORTS_P_C1

def lean_toolchain():
    """(lean executable, lean/ workspace, LEAN_PATH) of this repository's Lean project, or None if the toolchain or
    the built library (the olean of LEAN_CHECK_IMPORTS[0]) is missing.  lean is run directly, not through lake, which
    takes a workspace lock (as skein/test_lean_engine.py does)."""
    ldir = _os.path.join(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), 'lean')
    try: tc = open(_os.path.join(ldir, 'lean-toolchain')).read().strip().replace('/', '--').replace(':', '---')
    except OSError: return None
    lean = _os.path.expanduser('~/.elan/toolchains/%s/bin/lean' % tc)
    lib = _os.path.join(ldir, '.lake', 'build', 'lib', 'lean')
    if not _os.path.isfile(lean) or not _os.path.isfile(_os.path.join(lib, *LEAN_CHECK_IMPORTS[0].split('.')) + '.olean'):
        return None
    paths = [lib]; pk = _os.path.join(ldir, '.lake', 'packages')
    for d in sorted(_os.listdir(pk)) if _os.path.isdir(pk) else []:
        paths.append(_os.path.join(pk, d, '.lake', 'build', 'lib', 'lean'))
    return lean, ldir, ':'.join(paths)

def lean_plat(word, bottom, top, L):
    """The Lean term of the plat <L/2, word, bottom, top> (Engine/Plat/Data.lean's Plat, pairings as lists of pairs)."""
    lp = lambda xs: '[%s]' % ', '.join('(%d, %d)' % tuple(x) for x in xs)
    return '(⟨%d, %s, %s, %s⟩ : JonesRec.Engine.Plat)' % (L // 2, str(list(word)), lp(bottom), lp(top))

def lean_check_source(word, cases, level=None, m=None, plat=None):
    """The Lean file of lean_check_run: (text, [(first line, label)]).  cases = {n: (kind, lo, hi, primes)}; the bound
    of colour n is that of `level`, default cert_level(kind).  Labels: 'knot', ('prime', p), (n, 'window'),
    (n, 'nodup'), (n, 'modulus') (the modulus theorem also names the certification theorem of (kind, level)).
    With m (the m-strand check, k = m - 1): it imports SharpSoundM.lean and states Valid k w (label 'valid') and
    IsKnotWordM k w ('knot'), the window with qLoM / qHiM (or jonesRadiusM), the bound jonesCoeffBoundLinM (or
    jonesCoeffBoundCrudeM) k w n, and names the theorem of CERT_THEOREMS_M (pipeline_sound_sharpM).
    With plat = (bottom, top, L, wr) (the plat check, P = lean_plat): it imports Recon/SharpSoundP.lean
    (lean_check_imports_p; Recon/Plat/QSound.lean on the stage-C1 fallback) and states IsPlatKnot P ('knot'),
    PlatParity P ('parity') and platWrithe P = wr ('writhe'), the window with qLoP / qHiP (or jonesRadiusP), the bound
    jonesCoeffBoundLinP P n (jonesCoeffBoundCrudeP at level 'crude'), and names the theorem of CERT_THEOREMS_P
    (pipeline_sound_sharpP; pipeline_sound_q_leP at level 'crude')."""
    w = '(%s : List ℤ)' % str(list(word)); nested = m is not None and plat is None
    if plat is not None:
        bottom, top, L, wr = plat; imports, bdef = lean_check_imports_p(), LEAN_BOUND_DEF_P
        opens = 'open JonesRec.Recon JonesRec.Recon.Le JonesRec.Engine.Plat'; kw = lean_plat(word, bottom, top, L)
        what = 'the %d-plat of the word %s with cups %s and caps %s' % (L, str(list(word)), bottom, top)
    elif nested:
        k = m - 1; imports, bdef = LEAN_CHECK_IMPORTS_M, LEAN_BOUND_DEF_M
        opens = 'open JonesRec.Recon JonesRec.Recon.Le JonesRec.TLC'; kw = '%d %s' % (k, w)
        what = 'the word %s on %d strands (its Markov closure drawn as the nested %d-plat)' % (str(list(word)), m, 2 * m)
    else:
        imports, bdef, opens, kw = LEAN_CHECK_IMPORTS, LEAN_BOUND_DEF, 'open JonesRec.Recon', w
        what = 'the word %s' % str(list(word))
    lines = ['import %s' % x for x in imports] + [
        '', '/-! Generated by skein/modjones.py --certify for %s: the hypotheses of the certification theorem' % what,
        'that are facts about the %s, the colours and the primes of this run. -/' % ('plat' if plat is not None else 'word'),
        '', opens, '']
    labels = []
    def thm(label, name, stmt, proof):
        labels.append((len(lines) + 1, label)); lines.append('theorem %s : %s := by %s' % (name, stmt, proof))
    if plat is not None:
        thm('knot', 'run_knot', 'IsPlatKnot %s' % kw, 'decide +kernel')
        thm('parity', 'run_parity', 'PlatParity %s' % kw, 'decide +kernel')
        thm('writhe', 'run_writhe', 'platWrithe %s = %d' % (kw, wr), 'decide +kernel')
    elif nested:
        thm('valid', 'run_valid', 'Valid %s' % kw, 'decide +kernel')
        thm('knot', 'run_knot', 'IsKnotWordM %s' % kw, 'decide +kernel')
    else:
        thm('knot', 'run_knot', 'IsKnotWord %s' % w, 'decide +kernel')
    for i, p in enumerate(sorted({p for _, _, _, ps in cases.values() for p in ps}, reverse=True)):
        thm(('prime', p), 'run_prime_%d' % i, 'Nat.Prime %d' % p, 'norm_num')
    lo_, hi_, rad = ('qLoP', 'qHiP', 'jonesRadiusP') if plat is not None else \
        ('qLoM', 'qHiM', 'jonesRadiusM') if nested else ('qLo', 'qHi', 'jonesRadius')
    for n, (kind, lo, hi, ps) in sorted(cases.items()):
        if kind == 'le': win = '%s %s %d = %d ∧ %s %s %d = %d' % (lo_, kw, n, lo, hi_, kw, n, hi)
        elif kind == 'crude': win = '-((%s %s %d / 4 : ℕ) : ℤ) = %d ∧ ((%s %s %d / 4 : ℕ) : ℤ) = %d' % (rad, kw, n, lo, rad, kw, n, hi)
        else: win = 'False'
        pl = '(%s : List ℕ)' % str(list(ps)); lv = level or cert_level(kind, nested, plat is not None)
        thm((n, 'window'), 'run_window_%d' % n, win, 'decide +kernel')
        thm((n, 'nodup'), 'run_nodup_%d' % n, '%s.Nodup' % pl, 'decide +kernel')
        thm((n, 'modulus'), 'run_modulus_%d' % n, '2 * %s %s %d < %s.prod' % (bdef.get(lv, 'noSuchBound'), kw, n, pl),
            'have _ := @%s; decide +kernel' % (cert_theorem(kind, lv, nested, plat is not None) or 'no_certification_theorem'))
    return '\n'.join(lines) + '\n', labels

_LEAN_FRESH = {}

def lean_library_fresh(lean, ldir, timeout=7200, module=None):
    """True iff `lake build` of the modules the per-run check imports succeeds (once per process and module; module
    defaults to LEAN_CHECK_IMPORTS[0], the m-strand check passes LEAN_CHECK_IMPORTS_M[0], the plat check
    lean_check_imports_p()[0]).  lean itself is run without lake and reads whatever oleans exist, so without this an
    edited but unrebuilt LeWindow.lean, CoeffLin.lean or SharpSound.lean (WindowM.lean, CoeffLinM.lean, SharpSoundM.lean;
    WindowP.lean, CoeffLinP.lean, SharpSoundP.lean) would be checked against stale definitions.
    Up-to-date builds take seconds."""
    import subprocess
    module = module or LEAN_CHECK_IMPORTS[0]; key = ldir if module == LEAN_CHECK_IMPORTS[0] else (ldir, module)
    if key in _LEAN_FRESH: return _LEAN_FRESH[key]
    lake = _os.path.join(_os.path.dirname(lean), 'lake')
    try:
        r = subprocess.run([lake, 'build', module], cwd=ldir, capture_output=True, text=True, timeout=timeout)
        ok = r.returncode == 0
    except (OSError, subprocess.TimeoutExpired):
        ok = False
    if not ok: print("per-run Lean check: `lake build %s` failed; colours stay uncertified" % module, flush=True)
    _LEAN_FRESH[key] = ok
    return ok

def lean_check_run(word, cases, level=None, timeout=7200, m=None, plat=None):
    """Run lean_check_source's file with `lean`: {n: True / False} (True iff every theorem the colour n relies on
    compiled), or None if there is no Lean toolchain or built library (lean_toolchain).  With m: the m-strand check
    (lean_check_source with m, after `lake build` of SharpSoundM); colour n then also relies on Valid.  With plat =
    (bottom, top, L, wr): the plat check (after `lake build` of Recon/SharpSoundP, or of Recon/Plat/QSound on the
    stage-C1 fallback); colour n then also relies on PlatParity and the writhe."""
    import subprocess, tempfile, shutil, re
    tc = lean_toolchain()
    if tc is None or not cases: return None
    lean, ldir, lpath = tc
    if plat is not None:
        if not lean_library_fresh(lean, ldir, module=lean_check_imports_p()[0]): return None
        text, labels = lean_check_source(word, cases, level, plat=plat)
    elif m is None:
        if not lean_library_fresh(lean, ldir): return None
        text, labels = lean_check_source(word, cases, level)
    else:
        if not lean_library_fresh(lean, ldir, module=LEAN_CHECK_IMPORTS_M[0]): return None
        text, labels = lean_check_source(word, cases, level, m=m)
    tmp = tempfile.mkdtemp(prefix='modjones_leancheck_'); path = _os.path.join(tmp, 'RunCheck.lean')
    open(path, 'w').write(text)
    try:
        r = subprocess.run([lean, path], cwd=ldir, capture_output=True, text=True, timeout=timeout,
                           env=dict(_os.environ, LEAN_PATH=lpath))
        out, code = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired:
        out, code = 'timeout', -1
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    failed = set(); unplaced = False
    for mt in re.finditer(r':(\d+):\d+: error', out):
        ln = int(mt.group(1)); owner = [lab for start, lab in labels if start <= ln]
        if owner: failed.add(owner[-1])
        else: unplaced = True          # an error before the first theorem (e.g. an import): nothing is checked
    if code != 0 and not failed: unplaced = True
    res = {}
    for n, (kind, lo, hi, ps) in cases.items():
        need = ['knot', (n, 'window'), (n, 'nodup'), (n, 'modulus')] + [('prime', p) for p in ps] + \
            (['parity', 'writhe'] if plat is not None else ['valid'] if m is not None else [])
        res[n] = not unplaced and not any(x in failed for x in need)
    return res

BRIDGE = {"3_1": (3, 1), "4_1": (5, 2), "5_1": (5, 1), "5_2": (7, 3), "6_1": (9, 2), "6_2": (11, 3), "6_3": (13, 5),
          "7_1": (7, 1), "7_2": (11, 2), "7_3": (13, 3), "7_4": (15, 4), "7_5": (17, 7), "7_6": (19, 7), "7_7": (21, 8),
          "8_1": (13, 2), "8_2": (17, 3), "8_3": (17, 4), "8_4": (19, 5), "8_6": (23, 10), "8_7": (23, 9), "8_8": (25, 9),
          "8_9": (25, 7), "8_11": (27, 10), "8_12": (29, 12), "8_13": (29, 11), "8_14": (31, 12)}
def cont_frac_odd(p, q):
    cs = []; a, b = p, q
    while b: c, r = divmod(a, b); cs.append(c); a, b = b, r
    if len(cs) % 2 == 0: cs = cs[:-1] + [cs[-1] - 1, 1]
    return cs
def plat_word(cf):
    w = []
    for i, c in enumerate(cf):
        gen = 2 if i % 2 == 0 else 1; sgn = 1 if i % 2 == 0 else -1
        w += [sgn * gen if c > 0 else -sgn * gen] * abs(c)
    return w
def fmt(P):
    return ' + '.join('%d*q^%d' % (c, e) if e else '%d' % c for e, c in sorted(P.items()))

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--braid'); ap.add_argument('--strands', type=int); ap.add_argument('--bridge')
    ap.add_argument('--plat2b', help='knot name: use its spherogram bridge (2b-plat) presentation')
    ap.add_argument('--plat', help='a plat given explicitly: the word (letters +-1..+-(L-1)) on L = 2b strands, with its '
                                   'cups --bottom and caps --top (route plat2b)')
    ap.add_argument('--bottom', help='--plat: the cups, b pairs of positions 1..L, e.g. "1 4, 2 3, 5 6" or [[1,4],[2,3],[5,6]]')
    ap.add_argument('--top', help='--plat: the caps (default the standard pairing (1,2)(3,4)... of the cups\' L)')
    ap.add_argument('--nmax', type=int, default=6); ap.add_argument('--nmin', type=int, default=1)
    ap.add_argument('--out'); ap.add_argument('--crossings', type=int, help='crossing number for the fallback degree bound (default: length of the word)')
    ap.add_argument('--qdeg', help='exact q-degree window "a2,a1,a0,b2,b1,b0": min deg a2 N^2+a1 N+a0, max deg b2 N^2+b1 N+b0')
    ap.add_argument('--sym-window', '--le-window', dest='sym_window', action='store_true',
                    help="the old symmetric window [-E, E] of Le's breadth bound instead of Le's centred window")
    ap.add_argument('--certify', action='store_true',
                    help="knot words on the braid route: Le's centred window and the linear-exponent coefficient bound, both "
                         "proved in Lean, primes until prod p > 2B, every point and the lift checked (pipeline_sound_sharp "
                         "on 3 strands; pipeline_sound_sharpM on any other number of strands, or with --nested: the nested "
                         "plat on the sparse plat engine with direct 6j families, MJ_PLAT_SIXJ=direct forced, the recurrence "
                         "families refused); plat knots on the plat routes (--bridge, --plat2b, --plat): Le's plat window "
                         "[qLoP, qHiP] and the sharp bound jonesCoeffBoundLinP, the plat on the same sparse engine "
                         "(pipeline_sound_sharpP, stage C2, or stage C1 with the crude bound if Recon/SharpSoundP.lean "
                         "is missing; the plat parity PlatParity decided in Lean per run); the word's "
                         "window and the primes re-checked in Lean (without the Lean toolchain and built library nothing is "
                         "certified); numpy backend and fast paths only; recomputes colours an --out file holds uncertified")
    ap.add_argument('--nested', action='store_true',
                    help="a 3-strand braid: evaluate its Markov closure as the nested 6-plat on the plat engine, as every "
                         "other number of strands is, instead of the 3-strand engine (under --certify the run then "
                         "instantiates pipeline_sound_sharpM at k = 2)")
    ap.add_argument('--engine-mirror', dest='engine_mirror', action='store_true',
                    help="evaluate every plat closure -- the 4-plat of --bridge too, which otherwise runs "
                         "plat_closure_fast -- on the sparse plat engine with the direct 6j families, the algorithm of "
                         "Lean's EngineP (Engine/Plat/Algorithm.lean); the same values.  --certify implies it")
    ap.add_argument('--jobs', type=int, default=1, help='primes evaluated in parallel processes')
    ap.add_argument('--chunk', type=int, default=4096, help='evaluation points per vectorised chunk')
    ap.add_argument('--slow', action='store_true', help='use the v1 dictionary-based closures')
    args = ap.parse_args()
    pres = None
    if args.plat2b:
        sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
        from bridgepres import bridge_presentation
        word, bottom, top, b_, wr = bridge_presentation(args.plat2b)
        m = 2 * b_; route = 'plat2b'; pres = {'bottom': bottom, 'top': top, 'writhe': wr}
        # the writhe the framing correction uses is spherogram's, recorded with the presentation; it must be the
        # orientation walk's (plat_writhe_general, Lean's platWrithe), which is what EngineP.jones uses
        if is_plat_knot(word, bottom, top, m) and plat_writhe_general(word, bottom, top, m) != wr:
            print("--plat2b %s: the recorded writhe %s is not the orientation walk's %d (plat_writhe_general, Lean's "
                  "platWrithe)" % (args.plat2b, wr, plat_writhe_general(word, bottom, top, m)), file=sys.stderr); sys.exit(2)
    elif args.plat is not None:
        import re as _re
        def pairing(txt):
            xs = [int(x) for x in _re.findall(r'\d+', txt or '')]
            if len(xs) % 2: raise ValueError(txt)
            return [[xs[i], xs[i + 1]] for i in range(0, len(xs), 2)]
        word = [int(x) for x in args.plat.replace(',', ' ').split()]
        try: bottom = pairing(args.bottom)
        except ValueError: bottom = None
        m = 2 * len(bottom or [])
        try: top = pairing(args.top) if args.top else [[2 * i + 1, 2 * i + 2] for i in range(m // 2)]
        except ValueError: top = None
        if not bottom or top is None or not is_plat(word, bottom, top, m):
            print("--plat refused: not a plat (Lean's IsPlat): --bottom and --top must be non-crossing perfect pairings of "
                  "1..L (L = 2b, b >= 1) and the letters must lie in 1..L-1 (got word %s, bottom %s, top %s)"
                  % (word, args.bottom, args.top), file=sys.stderr); sys.exit(2)
        route = 'plat2b'; pres = {'bottom': bottom, 'top': top, 'writhe': plat_writhe_general(word, bottom, top, m)}
    elif args.bridge:
        p_, q_ = BRIDGE[args.bridge] if args.bridge in BRIDGE else [int(x) for x in args.bridge.split()]
        word = plat_word(cont_frac_odd(p_, q_)); m = 4; route = 'plat'
    else:
        word = [int(x) for x in args.braid.split()]; m = args.strands or max([abs(x) for x in word] + [0]) + 1; route = 'markov'
        if m < 1 or not all(1 <= abs(l) <= m - 1 for l in word):
            print("--braid: a braid on %d strands has letters in 1..%d (got %s)" % (m, m - 1, word), file=sys.stderr); sys.exit(2)
        if args.nested and m == 3: pres = {'nested': True}     # recorded as the run's 'plat': resumes only such files
        if markov_nested(m, pres):
            pp = markov_to_plat(word, m)
            print("Markov closure on %d strands, evaluated as the nested %d-plat (b = %d, cups and caps (i, %d-i)), writhe "
                  "%d; %s" % (m, 2 * m, m, 2 * m + 1, pp['writhe'], 'a knot (one %d-cycle)' % m if is_knot_word_m(word, m)
                              else 'not a knot (the permutation is not one %d-cycle)' % m), flush=True)
    if args.nested and route != 'markov':
        print("--nested applies to --braid (a Markov closure) only", file=sys.stderr); sys.exit(2)
    c = args.crossings or len(word)
    qd = [int(x) for x in args.qdeg.split(',')] if args.qdeg else None
    try:
        wr = closure_writhe(word, route, pres)
    except AssertionError:               # plat_writhe orients the closure, so a link stops here, before the scope tests
        print("the %s closure is not a knot: the plat routes need a knot%s" % (route, ', and --certify refuses links'
              if args.certify else ''), file=sys.stderr); sys.exit(2)
    cups, caps = (pres or {}).get('bottom'), (pres or {}).get('top')
    # nested: the m-strand Markov closure on the plat engine, the scope of the m-strand theorems (Recon/SharpSoundM.lean)
    nested = route == 'markov' and markov_nested(m, pres)
    scope = route == 'markov' and not nested and is_knot_word3(word)
    scopeM = nested and m >= 2 and is_knot_word_m(word, m)
    # the plat routes: the scope of the plat theorems (Recon/Plat/QSound.lean), a plat knot with the plat parity whose
    # framing uses Lean's platWrithe
    platr = route in ('plat', 'plat2b')
    pb, pt, pL = plat_pairings(word, m, route, pres) if platr else (None, None, None)
    scopeP = platr and is_plat(word, pb, pt, pL) and plat_scope(word, pb, pt, pL) and wr == plat_writhe_general(word, pb, pt, pL)
    if args.engine_mirror or args.certify:
        # the engine mirror: every plat closure on the sparse engine with the direct 6j families (Lean's EngineP)
        why = []
        env6j = _os.environ.get('MJ_PLAT_SIXJ')
        if env6j is not None and env6j.lower() != 'direct' and (route != 'markov' or nested):
            why.append('MJ_PLAT_SIXJ=%s (the recurrence 6j families are not the algorithm Lean\'s EngineP writes)' % env6j)
        if args.slow and args.engine_mirror: why.append('--slow (the v1 closures are not the engine Lean specifies)')
        if why and args.engine_mirror and not args.certify:
            print("--engine-mirror refused: " + '; '.join(why), file=sys.stderr); sys.exit(2)
        if not why:
            ENGINE_MIRROR = True
            if route != 'markov' or nested: PLAT_SIXJ = 'direct'
    if args.certify:
        why = []
        if platr:
            if not is_plat(word, pb, pt, pL):
                why.append("the plat is not a plat in Lean's sense (IsPlat: non-crossing perfect pairings of 1..%d, letters "
                           "in 1..%d)" % (pL, pL - 1))
            elif pL < 4:
                why.append('a 2-plat (b = 1): the Python special-cases it (plat_closure_general), not the engine compared '
                           'with Lean\'s EngineP')
            elif plat_traverse(word, pb, pt, pL)[0] != 1:
                why.append('the plat is a link (%d components), not a plat knot (IsPlatKnot), which is the scope of the Lean '
                           'theorem' % plat_traverse(word, pb, pt, pL)[0])
            elif not plat_parity_lean(word, pb, pt, pL):
                why.append('the plat parity PlatParity fails (platWrithe + platAnti + |Eword| + 1 is odd), a hypothesis of '
                           'the plat theorem')
            elif wr != plat_writhe_general(word, pb, pt, pL):
                why.append('the writhe the framing uses (%d) is not the orientation walk\'s (%d, Lean\'s platWrithe)'
                           % (wr, plat_writhe_general(word, pb, pt, pL)))
            env6j = _os.environ.get('MJ_PLAT_SIXJ')
            if env6j is not None and env6j.lower() != 'direct':
                why.append('MJ_PLAT_SIXJ=%s (the recurrence 6j families are not the algorithm Lean\'s EngineP writes; '
                           'certified plat runs use the direct families)' % env6j)
        elif nested:
            if m == 1:
                why.append('a braid on 1 strand (the empty word): its 2-plat is special-cased in the Python, not the engine '
                           'compared with Lean\'s EngineP')
            elif not scopeM:
                why.append('the word is not a knot word on %d strands (IsKnotWordM: its permutation is one %d-cycle), which '
                           'is the scope of the Lean theorem' % (m, m))
            env6j = _os.environ.get('MJ_PLAT_SIXJ')
            if env6j is not None and env6j.lower() != 'direct':
                why.append('MJ_PLAT_SIXJ=%s (the recurrence 6j families are not the algorithm Lean\'s EngineP writes; '
                           'certified %d-strand runs use the direct families)' % (env6j, m))
        elif not scope: why.append('the word is not a 3-strand knot word on the braid (markov) route, which is the scope of the Lean theorem')
        if args.slow: why.append('--slow (the v1 closures are not the engine Lean specifies)')
        if not SIXJ_FAST: why.append('MJ_SIXJ=slow')
        if MJ_BACKEND != 'numpy': why.append('MJ_BACKEND=%s (certified runs use numpy)' % MJ_BACKEND)
        if qd or args.sym_window: why.append("--qdeg / --sym-window (certified runs use Le's proved window)")
        if why:
            print("--certify refused: " + '; '.join(why), file=sys.stderr); sys.exit(2)
        if nested:
            PLAT_SIXJ = 'direct'   # the direct 6j families: plat_closure then runs the sparse engine Lean's EngineP mirrors
            print("--certify on %d strands: the nested %d-plat on the sparse plat engine with the direct 6j families; "
                  "theorem %s" % (m, 2 * m, cert_theorem(CERT_KIND, nested=True)), flush=True)
        if platr:
            PLAT_SIXJ = 'direct'; ENGINE_MIRROR = True
            lvP = cert_level(CERT_KIND, plat=True)
            print("--certify on the %d-plat (b = %d, cups %s, caps %s, writhe %d): the sparse plat engine with the direct 6j "
                  "families (Lean's EngineP); theorem %s (%s)"
                  % (pL, pL // 2, pb, pt, wr, cert_theorem(CERT_KIND, plat=True),
                     "stage C2: Le's plat window, the sharp bound jonesCoeffBoundLinP" if lvP == 'lin' else
                     "stage C1: Le's plat window, the crude bound jonesCoeffBoundCrudeP"), flush=True)
            if lvP != 'lin':
                print("WARNING: lean/JonesRec/Recon/SharpSoundP.lean is missing: falling back to stage C1 "
                      "(pipeline_sound_q_leP, the crude bound); recorded as cert_fallback", file=sys.stderr, flush=True)
    eng = engine_switches(args.slow); eng_ok = engine_pinned(args.slow, nested, plat=platr)
    if ENGINE_MIRROR and (args.engine_mirror or nested or route in ('plat', 'plat2b')): eng['engine_mirror'] = True
    if args.engine_mirror:
        print("--engine-mirror: closure engine %s" % closure_engine(route, m, not args.slow, max(args.nmax - 1, 0), pres)
              + (" (the 3-strand engine, itself the mirror of Lean's Engine.jones)" if route == 'markov' and not nested else
                 " (Lean's EngineP)"), flush=True)
    results = {}; foreign = False
    if args.out:
        try: stored = json.load(open(args.out)); results = stored['values']
        except Exception: stored, results = {}, {}
        # Resume only from a file of this presentation: its colours are J of the word it records, and under --certify
        # a stored certified colour is skipped, so a file of another word would be relabelled as this one (and its
        # certificates with it).  A file that records no word (written by another tool, e.g. aj's cache) is resumed
        # from, but none of its colours counts as certified: --certify recomputes them, and their flags are cleared.
        norm = lambda x: json.loads(json.dumps(x))
        here = {'word': norm(word), 'strands': m, 'route': route, 'plat': norm(pres)}
        if results and stored.get('word') is not None:
            there = {'word': stored.get('word'), 'strands': stored.get('strands'), 'route': stored.get('route'),
                     'plat': stored.get('plat')}
            diff = [k for k in here if here[k] != there[k]]
            if diff:
                print("--out %s refused: it holds colours of another presentation (%s: stored %s, this run %s); use "
                      "another --out file" % (args.out, ', '.join(diff), '; '.join('%s=%s' % (k, there[k]) for k in diff),
                                              '; '.join('%s=%s' % (k, here[k]) for k in diff)), file=sys.stderr)
                sys.exit(2)
        elif results:
            foreign = True
            for v in results.values():
                if isinstance(v, dict) and v.get('certified'):
                    v['certified'] = False; v['cert_theorem'] = None
                    if 'lean_checked' in v: v['lean_checked'] = None
    status = 0
    todo = []
    # a stored colour counts as certified only if the per-run Lean check proved its facts (lean_checked true)
    stored_cert = lambda e: not foreign and bool(e.get('certified')) and e.get('lean_checked') is True
    for N in range(args.nmin, args.nmax + 1):
        if str(N) in results:
            if not (args.certify and not stored_cert(results[str(N)])): continue
            print("N=%d: the stored colour is not certified with a Lean check; recomputing it under --certify" % N, flush=True)
        todo.append(N)
    lean_ok = {}; cases = {}
    if args.certify and todo:
        # the Lean check of this run's word, windows and primes, before any engine work (they depend on N only)
        mw = m if nested else None      # the m-strand window, bound and Lean check (k = m - 1)
        for N in todo:
            if platr:
                lo, hi = certify_window_p(word, pb, pt, pL, N - 1, wr=wr)
                B = lean_coeff_bound_p(word, pb, pt, pL, N - 1, cert_level(CERT_KIND, plat=True))
            else:
                lo, hi = certify_window(word, N - 1, m=mw)
                B = lean_coeff_bound(word, N - 1, cert_level(CERT_KIND, nested), *([m] if nested else []))
            cases[N - 1] = (CERT_KIND, lo, hi, cert_primes_for(B))
        t0 = time.time()
        if platr: lean_ok = lean_check_run(word, cases, plat=(pb, pt, pL, wr))
        elif nested: lean_ok = lean_check_run(word, cases, m=m)
        else: lean_ok = lean_check_run(word, cases)
        if lean_ok is None:
            print("Lean check: no Lean toolchain or built library (lean/.lake; run `lake build` there); lean_checked is "
                  "recorded as null and every colour of this run is recorded UNCERTIFIED", flush=True)
            print("WARNING: --certify without the per-run Lean check certifies nothing", file=sys.stderr, flush=True)
            lean_ok = {}
        else:
            bad = sorted(n + 1 for n, ok in lean_ok.items() if not ok)
            print("Lean check (%.1f s): %s, %d primes, distinct, 2B < prod p for N = %d..%d: %s" % (
                  time.time() - t0, 'IsPlatKnot, PlatParity, platWrithe, qLoP/qHiP' if platr else
                  'Valid, IsKnotWordM, qLoM/qHiM' if nested else 'IsKnotWord, qLo/qHi', len({p for c in cases.values() for p in c[3]}), min(todo), max(todo),
                  'all proved' if not bad else 'FAILED at N = %s; those colours will be uncertified' % bad), flush=True)
            if bad: print("WARNING: the Lean check failed at N = %s" % bad, file=sys.stderr, flush=True)
    for N in todo:
        prev = results.get(str(N))
        t0 = time.time(); n = N - 1; K = generic_K(N, closure_bridges(route, m)); widen_factor = None; primes = PRIMES
        FALLBACKS[0] = 0
        run = lambda lo, hi, primes, **kw: coloured_jones_mod(word, m, n, route, primes, lo, hi, chunk=args.chunk, jobs=args.jobs,
                                                              fast=not args.slow, pres=pres, **kw)
        if args.certify:
            kind = CERT_KIND
            if platr:
                lo, hi = certify_window_p(word, pb, pt, pL, n, kind, wr)
                B = lean_coeff_bound_p(word, pb, pt, pL, n, cert_level(kind, plat=True))
                # EngineGenericP g b n at every point the filter admits (hgood of pipeline_sound_q_leP)
                assert K >= lean_generic_K(n, pL // 2), "generic_K(%d, %d) = %d < platGenOrder %d %d" % (N, pL // 2, K, pL // 2, n)
            else:
                lo, hi = certify_window(word, n, m=m if nested else None)
                B = lean_coeff_bound(word, n, cert_level(kind, nested), *([m] if nested else []))
            primes = cert_primes_for(B)
            if nested:   # EngineGenericP g m n at every point the filter admits (hgood of pipeline_sound_sharpM)
                assert K >= lean_generic_K(n, m), "generic_K(%d, %d) = %d < platGenOrder %d %d" % (N, m, K, m, n)
            out = run(lo, hi, primes, cert_bound=B, check_all=True)
            if out is None:
                msg = ("N=%d: --certify FAILED: the engine's values do not fit a Laurent polynomial on the proved window "
                       "[%d, %d] (%s), so the Python is not computing %s" % (N, lo, hi, cert_theorem(kind, nested=nested, plat=platr),
                                                                             'EngineP.jones' if nested or platr else 'Engine.jones'))
                print(msg, flush=True); print(msg, file=sys.stderr, flush=True)
                if LE_FAILURE_RAISES: raise RuntimeError(msg)
                status = 1; break
        else:
            if qd: kind = 'qdeg'; lo, hi = qd[0] * N * N + qd[1] * N + qd[2], qd[3] * N * N + qd[4] * N + qd[5]
            elif args.sym_window: kind = 'sym'; E = degree_bound(N, c); lo, hi = -E, E
            elif platr: kind = 'le'; lo, hi = certify_window_p(word, pb, pt, pL, n, 'le', wr)    # [qLoP, qHiP]
            else: kind = 'le'; lo, hi = le_window_q(*first_window_a(word, m, route, n, wr, cups, caps))
            out = run(lo, hi, PRIMES)
            if out is None and scope and kind == 'le':
                msg = ("N=%d: interpolation FAILED on Le's centred window [%d, %d] for a 3-strand knot word.  That window is "
                       "proved (lean/JonesRec/Recon/LeWindow.lean: jonesQ_supportedIn_le), so the engine is not computing "
                       "Engine.jones (or the window mirror is wrong)." % (N, lo, hi))
            elif out is None and scopeM and kind == 'le':
                msg = ("N=%d: interpolation FAILED on Le's centred window [%d, %d] for a knot word on %d strands.  That "
                       "window is proved (lean/JonesRec/Recon/Le/WindowM.lean: jonesQM_supportedIn_le), so the engine is "
                       "not computing EngineP.jones on the nested plat (or the window mirror is wrong)." % (N, lo, hi, m))
            elif out is None and scopeP and kind == 'le':
                msg = ("N=%d: interpolation FAILED on Le's plat window [%d, %d] (qLoP, qHiP) for a plat knot with the plat "
                       "parity.  That window is proved (lean/JonesRec/Recon/Le/WindowP.lean: jonesQP_supportedIn_le), so "
                       "the engine is not computing EngineP.jones on the plat (or the window mirror is wrong)." % (N, lo, hi))
            if out is None and (scope or scopeM or scopeP) and kind == 'le':
                print(msg, flush=True); print(msg, file=sys.stderr, flush=True)
                if LE_FAILURE_RAISES: raise RuntimeError(msg)
                print("LE_FAILURE_RAISES is off: falling back, recorded uncertified", flush=True)
            for widen in (1, 2, 4, 8):   # fallback: Le's symmetric breadth window ('sym'), then widened ('widened')
                if out is not None: break
                if widen == 1 and kind == 'sym': continue
                print("N=%d: interpolation failed on the %s window, retrying with Le's symmetric window%s"
                      % (N, kind, (" widened %dx" % widen) if widen > 1 else ""), flush=True)
                E = degree_bound(N, c) * widen; lo, hi = -E, E
                if widen == 1: kind = 'sym'
                else: kind = 'widened'; widen_factor = widen
                out = run(lo, hi, PRIMES)
        if out is None: print("N=%d: interpolation failed (raise the degree bound)" % N); break
        P, nprimes = out
        used = list(primes[:nprimes])
        cert, conds = certificate(word, m, route, n, kind, K, used, hval=args.certify, engine_ok=eng_ok, nested=nested, pres=pres)
        lean_checked = None
        if args.certify:
            lean_checked = lean_ok.get(n)
            if lean_checked is not None and cases.get(n) != (kind, lo, hi, used): lean_checked = False  # not what Lean saw
            conds['lean_checked'] = lean_checked
            # certified needs the per-run Lean check: without it (null) window, primes and modulus rest on Python
            # mirrors only; cert_conditions then still shows which Python checks held
            if lean_checked is not True: cert = False
        dt = time.time() - t0
        entry = {'J_normalised_q': fmt(P), 'terms': len(P), 'primes': nprimes, 'seconds': round(dt, 1), 'points': hi - lo + 9,
                 'qdeg': [min(P), max(P)], 'window': [lo, hi], 'window_kind': kind, 'generic_K': K, 'primes_used': used,
                 'certified': cert, 'cert_theorem': cert_theorem(kind, nested=nested, plat=platr) if cert else None,
                 'cert_conditions': conds,
                 'bound_bits': (2 * lean_coeff_bound(word, n, cert_level(kind))).bit_length() if scope else
                               (2 * lean_coeff_bound(word, n, cert_level(kind, True), m)).bit_length() if scopeM else
                               (2 * lean_coeff_bound_p(word, pb, pt, pL, n, cert_level(kind, plat=True))).bit_length()
                               if scopeP else None,
                 'backend': MJ_BACKEND, 'engine': dict(eng, **closure_record(route, m, not args.slow, n, pres))}
        if widen_factor: entry['widen_factor'] = widen_factor
        if args.certify: entry['lean_checked'] = lean_checked
        if args.certify and platr:
            # the plat bound level this colour was certified against: 'lin' (stage C2, pipeline_sound_sharpP), or the
            # stage-C1 fallback when Recon/SharpSoundP.lean is missing (plat_sharp_available)
            entry['cert_bound_level'] = cert_level(kind, plat=True)
            if entry['cert_bound_level'] != 'lin':
                entry['cert_fallback'] = 'stage C1: lean/JonesRec/Recon/SharpSoundP.lean missing; crude bound jonesCoeffBoundCrudeP'
        if prev is not None:
            entry['agrees_with_stored'] = prev.get('J_normalised_q') == entry['J_normalised_q']
            if not entry['agrees_with_stored']:
                msg = "WARNING N=%d: the recomputed colour differs from the stored uncertified one" % N
                print(msg, flush=True); print(msg, file=sys.stderr, flush=True)
        results[str(N)] = entry
        print("N=%2d: %6.1f s, %d terms, %d primes, %d points, q-degrees [%d, %d], window %s [%d, %d]%s%s" % (
              N, dt, len(P), nprimes, hi - lo + 9, min(P), max(P), kind, lo, hi,
              ", CERTIFIED (%s)" % cert_theorem(kind, nested=nested, plat=platr) if cert else "",
              (", %d recurrence fallbacks" % FALLBACKS[0]) if FALLBACKS[0] else ""), flush=True)
        if args.out:
            json.dump({'word': word, 'strands': m, 'route': route, 'values': results, **({'plat': pres} if pres else {}),
                       'presentation': presentation_record(word, m, route, pres)}, open(args.out, 'w'), indent=1)
    if status: sys.exit(status)

# ----------------------------------------------------------------------------------------------
def jones_at_points(word, m, route, p, apts, nmax, chunk=256, nmin=0, bottom=None, top=None, writhe=None,
                    on_block=None, block_colours=0):
    """Pointwise generator for the q-holonomic solver: J_K(N)/[N] (unknot = 1, q = A^-4) for N = 1..nmax at the
    Kauffman points A = apts (int64 array in GF(p)); returns an int64 array (nmax, K) with row N-1 = J(N) at q = A^-4.
    No interpolation: each colour costs one closure evaluation per point (cost grows like N^4 for the 3-braid route).

    `on_block(apts_chunk, nlo, values)` is called every `block_colours` colours with the slice just finished, so a
    caller can persist progress WITHIN a colour range.  Without it the only unit of progress is the whole call, which
    for a deep range is many hours -- a run that is interrupted then has nothing to show, however long it ran.  The
    per-colour caches live across the whole call either way, so checkpointing costs nothing but the callback."""
    apts = np.asarray(apts, dtype=np.int64); K = len(apts)
    w = writhe if writhe is not None else (plat_writhe(word) if route == 'plat' else sum(1 if l > 0 else -1 for l in word))
    out = np.full((nmax, K), -1, dtype=np.int64)     # -1, not empty: rows below nmin are the store's "not computed" sentinel
    for s in range(0, K, chunk):
        mp = ModPoints(p, apts[s:s + chunk]); done = nmin
        for N in range(nmin + 1, nmax + 1):
            n = N - 1
            mp.cache = {k: v for k, v in mp.cache.items() if k[0] in ('apow', 'qint', 'qfact', 'qfacti', 'qftab', 'qinttab', 'qint_den_inv')}   # drop per-colour 6j/tet/theta entries, keep the tables that only grow
            mp.qftab_L = 3 * n + 4; qfact_tables(mp, mp.qftab_L)                                                   # one factorial table (and inversion) per colour
            val = closure_values(mp, word, m, route, n, {'bottom': bottom, 'top': top})
            J = mp.mul(val, mp.apow(-w * n * (n + 2)))
            if (n * (w + 1)) % 2: J = mp.neg(J)
            out[N - 1, s:s + chunk] = mp.mul(J, mp.inv(mp.qint(N)))
            if on_block and block_colours and (N - nmin) % block_colours == 0:
                on_block(apts[s:s + chunk], done, out[done:N, s:s + chunk]); done = N
        if on_block and done < nmax: on_block(apts[s:s + chunk], done, out[done:nmax, s:s + chunk])
    return out
