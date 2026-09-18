"""q-holonomic solver at points: recurrences of q-holonomic sequences by specialising q -> g in GF(p).

Port of the Jones Recurrence eval-at-g pipeline (ahat_detect / ahat_extract / modp_batch / qholo / derive_box in
~/Projects/apoly/Jones Recurrence) onto the skein engine, with 31-bit primes and batched elimination over points:

  * a sequence s(0), s(1), ... of Laurent polynomials in q is q-holonomic; an operator T = sum_{b<=r, j<=d} u_{bj}(q) x^j E^b
    annihilates it iff  sum_{b,j} u_{bj}(q) q^{jk} s(k+b) = 0  for every window k >= 0 (x acts as q^k at index k, E shifts).
    Two instances: s(k) = C(k), the Habiro coefficients (rec_C), and s(k) = J(k+1), the coloured Jones values (Ahat),
    i.e. the meridian is M = q^{colour-1} as in the Jones Recurrence database and in aj/pmbasis.py.
  * at a point q = g every cell (b, j) collapses to one unknown number and every window gives one scalar equation, so a
    nullspace of a (#windows x #cells) matrix over GF(p) gives the operator at g up to a scalar; normalised by a monomial
    corner cell, the per-cell values over many points are the values of Laurent polynomials, recovered by a Vandermonde
    solve on a band of exponents, CRT over primes and rational reconstruction.  Colours are the cheap resource here:
    the skein engine evaluates J(N) at points directly (no interpolation), and rec_C extends C(k), hence J(N), at a
    point to any colour in scalar arithmetic.
  * certificates: kernel dimension agreeing at every point; band guards; exact annihilation of every honest window over
    Z (Sage/FLINT); for rec_C the Laurent-extension oracle (extending with the candidate must stay in Z[q, 1/q]).

    sage -python aj/qholo.py recC KNOT [--nmax N] [--max-order R] [--max-degree D] [--primes k] [--procs P]
    sage -python aj/qholo.py ahat KNOT [--order r --qdeg d | cells from SkeinA] [--primes k] [--procs P]
"""
import sys, os, json, time, math, argparse, random
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'skein'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

MARGIN = 10          # extra windows beyond the unknown count in every detection / extraction system
GUARD = 8            # the reconstructed exponent support must stay this far from the band edges
NUSE_EXTRA = 60      # windows beyond the cell count for the Ahat nullspace (ahat_extract's choice)
MAX_POINTS = 2400    # widest interpolation band tried with one reference cell before switching to the next candidate


# ----------------------------------------------------------------------------------------------------------------------
# primes and points
# ----------------------------------------------------------------------------------------------------------------------
def _is_prime(n):
    if n < 2 or n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

PRIMES = [c * (1 << 24) + 1 for c in range(127, 0, -1) if _is_prime(c * (1 << 24) + 1)]   # 31-bit, 2^24 | p-1

def pow_mod(a, e, p):
    """a^e mod p for an int64 array a and integer e >= 0."""
    x = np.ones_like(a); b = a % p
    while e:
        if e & 1: x = x * b % p
        b = b * b % p; e >>= 1
    return x

def inv_mod(a, p): return pow_mod(a, p - 2, p)

def order_ok(qv, p, mmax):
    """Mask of q values with q^m != 1 for 1 <= m <= mmax, so no quantum integer, Habiro factor or twist vanishes up to
    that colour.  Used to re-validate stored points when the colour count grows."""
    x = qv.copy() % p; ok = np.ones(qv.shape[0], dtype=bool)
    for _ in range(mmax):
        ok &= x != 1; x = x * qv % p
    return ok

def points_for(knot, p, count, nmax, seed=1):
    """A point set of the requested size that reuses what the store already holds.  Growing the colour count tightens the
    condition a point must satisfy, so stored points are re-validated rather than regenerated: those that survive are
    kept (only a q of small multiplicative order is dropped) and the deterministic stream tops the rest up.  This is what
    makes growth cheap -- a kept point needs only the colours it is missing, never the ones already computed."""
    from jdb import JDB
    mmax = 3 * nmax + 4
    a_st, _ = JDB().points(knot, p)
    keep = []
    if a_st is not None and a_st.shape[0]:
        ok = order_ok(pow_mod(a_st % p, p - 1 - 4, p), p, mmax)
        keep = [int(a) for a, o in zip(a_st, ok) if o]
    out = keep[:count]; seen = set(out)
    if len(out) < count:
        for a in kauffman_points(p, count + len(keep), mmax, seed):
            if len(out) >= count: break
            if int(a) not in seen: out.append(int(a)); seen.add(int(a))
    return np.array(out[:count], dtype=np.int64)

def kauffman_points(p, count, mmax, seed):
    """Kauffman points a in GF(p) with q = a^-4 pairwise distinct and q^m != 1 for 1 <= m <= mmax (no quantum integer,
    Habiro factor or twist can vanish for colours up to ~mmax/3)."""
    rng = random.Random(seed * 1000003 + p); apts, qs = [], set()
    while len(apts) < count:
        a = rng.randrange(2, p - 1); q = pow(a, p - 1 - 4, p)
        if q in qs or q == 1: continue
        x, ok = 1, True
        for m in range(1, mmax + 1):
            x = x * q % p
            if x == 1: ok = False; break
        if ok: qs.add(q); apts.append(a)
    return np.array(apts, dtype=np.int64)


# ----------------------------------------------------------------------------------------------------------------------
# sequences at points (all arrays (len, K) int64, values in [0, p))
# ----------------------------------------------------------------------------------------------------------------------
def eval_laurent(polys, q, p):
    """polys: list of {e: c} integer Laurent polynomials -> (len(polys), K) values at the points q."""
    K = q.shape[0]; emax = max((max(abs(e) for e in d) for d in polys if d), default=0)
    pos = np.empty((emax + 1, K), dtype=np.int64); pos[0] = 1
    for e in range(1, emax + 1): pos[e] = pos[e - 1] * q % p
    qi = inv_mod(q, p); neg = np.empty((emax + 1, K), dtype=np.int64); neg[0] = 1
    for e in range(1, emax + 1): neg[e] = neg[e - 1] * qi % p
    out = np.zeros((len(polys), K), dtype=np.int64)
    for i, d in enumerate(polys):
        if not d: continue
        es = np.fromiter(d.keys(), dtype=np.int64, count=len(d)); cs = np.fromiter((c % p for c in d.values()), dtype=np.int64, count=len(d))
        pw = np.where(es[:, None] >= 0, pos[np.abs(es)], neg[np.abs(es)])          # (terms, K)
        acc = np.zeros(K, dtype=np.int64)
        for s in range(0, len(es), 4096): acc = (acc + (cs[s:s + 4096, None] * pw[s:s + 4096] % p).sum(axis=0)) % p
        out[i] = acc
    return out

def habiro_C_at(J, q, p):
    """Habiro coefficients at points: J (n, K) with J[N-1] = J(N)|_q -> C (n, K) with C[k] = C(k)|_q, from
    J(N) = sum_{k<N} C(k) sigma_k(N), sigma_k(N) = prod_{j=1..k} (q^N + q^-N - q^j - q^-j)."""
    n, K = J.shape; qi = inv_mod(q, p)
    qp = np.empty((n + 1, K), dtype=np.int64); qn = np.empty((n + 1, K), dtype=np.int64); qp[0] = qn[0] = 1
    for m in range(1, n + 1): qp[m] = qp[m - 1] * q % p; qn[m] = qn[m - 1] * qi % p
    A = (qp + qn) % p                                            # A[N] = q^N + q^-N
    C = np.zeros((n, K), dtype=np.int64)
    for k in range(n):
        N = k + 1
        # sigma_kk(N) for kk = 0..k as a running product over j
        pr = np.ones(K, dtype=np.int64); s = np.zeros(K, dtype=np.int64)
        for kk in range(k):
            s = (s + C[kk] * pr) % p
            pr = pr * ((A[N] - qp[kk + 1] - qn[kk + 1]) % p) % p
        C[k] = (J[k] - s) % p * inv_mod(pr, p) % p
    return C

def extend_C_at(C, rec, q, p, kmax):
    """Extend C (n, K) to (kmax+1, K) with rec_C at the points: rec = (order r, cells {(b, j): {e: c}}), the identity
    sum_{b<=r, j} u_{bj}(q) q^{jm} C(m+b) = 0 solved for C(m+r)."""
    r, cells = rec; n, K = C.shape
    jmax = max(j for (_, j) in cells)
    U = {bj: eval_laurent([d], q, p)[0] for bj, d in cells.items()}         # u_{bj}(q) at the points
    out = np.zeros((kmax + 1, K), dtype=np.int64); out[:n] = C
    qm = pow_mod(q, n - r, p)                                                # q^m for the first new window m = n - r
    for m in range(n - r, kmax + 1 - r):
        qmj = [np.ones(K, dtype=np.int64)]
        for j in range(1, jmax + 1): qmj.append(qmj[-1] * qm % p)
        a = [np.zeros(K, dtype=np.int64) for _ in range(r + 1)]
        for (b, j), u in U.items(): a[b] = (a[b] + u * qmj[j]) % p
        s = np.zeros(K, dtype=np.int64)
        for b in range(r): s = (s + a[b] * out[m + b]) % p
        if np.any(a[r] == 0): raise ZeroDivisionError("rec_C leading coefficient vanishes at a point (window %d)" % m)
        out[m + r] = (p - s) % p * inv_mod(a[r], p) % p
        qm = qm * q % p
    return out

def J_from_C_at(C, q, p, nmax):
    """J(N)|_q for N = 1..nmax from C (>= nmax, K): J(N) = sum_{k<N} C(k) sigma_k(N), vectorised over N."""
    K = q.shape[0]; qi = inv_mod(q, p)
    Ns = np.arange(1, nmax + 1)
    qp = np.empty((nmax + 1, K), dtype=np.int64); qn = np.empty((nmax + 1, K), dtype=np.int64); qp[0] = qn[0] = 1
    for m in range(1, nmax + 1): qp[m] = qp[m - 1] * q % p; qn[m] = qn[m - 1] * qi % p
    A = (qp[1:] + qn[1:]) % p                                    # (nmax, K): q^N + q^-N
    J = np.zeros((nmax, K), dtype=np.int64); pr = np.ones((nmax, K), dtype=np.int64)
    for k in range(nmax):
        live = Ns > k                                            # sigma_k(N) = 0 for k >= N
        J[live] = (J[live] + C[k][None, :] * pr[live]) % p
        pr = pr * ((A - qp[k + 1][None, :] - qn[k + 1][None, :]) % p) % p
    return J


# ----------------------------------------------------------------------------------------------------------------------
# linear algebra mod p
# ----------------------------------------------------------------------------------------------------------------------
def rref_mod(A, p):
    """RREF of an int64 matrix mod p (values < 2^31 so products fit int64). Returns (R, pivot columns)."""
    A = A % p; R, C = A.shape; piv = []; r = 0
    for col in range(C):
        if r >= R: break
        nz = np.nonzero(A[r:, col])[0]
        if nz.size == 0: continue
        pr = r + nz[0]
        if pr != r: A[[r, pr]] = A[[pr, r]]
        A[r] = A[r] * pow(int(A[r, col]), p - 2, p) % p
        rows = np.nonzero(A[:, col])[0]; rows = rows[rows != r]
        if rows.size: A[rows] = (A[rows] - np.outer(A[rows, col], A[r])) % p
        piv.append(col); r += 1
    return A, piv

def nullspace_mod(A, p):
    """Right nullspace basis of A mod p as an (dim, C) array."""
    R, piv = rref_mod(A, p); C = A.shape[1]; pset = set(piv); free = [c for c in range(C) if c not in pset]
    B = np.zeros((len(free), C), dtype=np.int64)
    for t, f in enumerate(free):
        B[t, f] = 1
        for i, pc in enumerate(piv): B[t, pc] = (-R[i, f]) % p
    return B

def batched_nullspace(M, p):
    """Nullspaces of a batch of matrices M (K, R, C) mod p sharing the generic pivot profile (points are generic).
    Returns (basis (K, dim, C), alive mask): points whose profile deviates from the majority are marked dead."""
    A = M % p; K, R, C = A.shape; piv = []; r = 0; alive = np.ones(K, dtype=bool); idx = np.arange(K)
    for col in range(C):
        if r >= R: break
        nz = A[:, r:, col] != 0; has = nz.any(axis=1)
        if has.sum() * 2 <= K:                                   # majority: free column
            alive &= ~has; continue
        alive &= has
        pr = r + nz.argmax(axis=1); pr = np.where(has, pr, r)
        rowr = A[idx, r].copy(); A[idx, r] = A[idx, pr]; A[idx, pr] = rowr
        inv = inv_mod(np.where(A[:, r, col] == 0, 1, A[:, r, col]), p)
        A[:, r] = A[:, r] * inv[:, None] % p
        f = A[:, :, col].copy(); f[:, r] = 0
        A = (A - f[:, :, None] * A[:, r, :][:, None, :]) % p
        piv.append(col); r += 1
    pset = set(piv); free = [c for c in range(C) if c not in pset]
    B = np.zeros((K, len(free), C), dtype=np.int64)
    for t, fcol in enumerate(free):
        B[:, t, fcol] = 1
        for i, pc in enumerate(piv): B[:, t, pc] = (-A[:, i, fcol]) % p
    return B, alive

def point_matrices(seq, cells, q, p, nrows, zero_cells=()):
    """Annihilation matrices at the points: M[k, c] = q^{j k} seq[k + b] for cells c = (b, j), windows k < nrows,
    followed by one row per cell in zero_cells forcing that coefficient to vanish.  seq: (>= nrows + max b, K).
    Returns (K, nrows + |zero_cells|, ncell)."""
    K = q.shape[0]; jmax = max(j for (_, j) in cells)
    qk = np.empty((nrows, K), dtype=np.int64); qk[0] = 1
    for k in range(1, nrows): qk[k] = qk[k - 1] * q % p
    qkj = [np.ones((nrows, K), dtype=np.int64)]
    for j in range(1, jmax + 1): qkj.append(qkj[-1] * qk % p)
    M = np.empty((nrows + len(zero_cells), len(cells), K), dtype=np.int64)
    for c, (b, j) in enumerate(cells): M[:nrows, c, :] = qkj[j] * seq[b:b + nrows] % p
    for r, c in enumerate(zero_cells): M[nrows + r] = 0; M[nrows + r, c, :] = 1
    return np.ascontiguousarray(M.transpose(2, 0, 1))

def vandermonde_solve(q, Y, es, p):
    """Coefficients c_e (e in es) with sum_e c_e q_i^e = Y[i, :] for the first len(es) points; returns (len(es), ncell)
    and the residual check on the remaining points (True if they all agree)."""
    n = len(es); qi = inv_mod(q, p)
    V = np.empty((q.shape[0], n), dtype=np.int64)
    for t, e in enumerate(es): V[:, t] = pow_mod(q, e, p) if e >= 0 else pow_mod(qi, -e, p)
    R, piv = rref_mod(np.concatenate([V[:n], Y[:n] % p], axis=1), p)
    if piv[:n] != list(range(n)): raise RuntimeError("singular Vandermonde system")
    X = R[:n, n:]
    ok = True
    if q.shape[0] > n:
        pred = np.zeros((q.shape[0] - n, Y.shape[1]), dtype=np.int64)
        for t in range(n): pred = (pred + V[n:, t:t + 1] * X[t:t + 1, :] % p) % p
        ok = np.array_equal(pred, Y[n:] % p)
    return X, ok


# ----------------------------------------------------------------------------------------------------------------------
# CRT, rational reconstruction, exact certificates
# ----------------------------------------------------------------------------------------------------------------------
def crt_pair(residues, primes):
    """residues: list over primes of int arrays (same shape) -> Python-int object array of CRT lifts in [0, prod)."""
    from functools import reduce
    Mtot = reduce(lambda a, b: a * b, primes); out = np.zeros(residues[0].shape, dtype=object)
    for r, pi in zip(residues, primes):
        Mi = Mtot // pi; yi = pow(Mi, pi - 2, pi); out = out + r.astype(object) * (Mi * yi)
    return out % Mtot, Mtot

def ratrec(x, Mtot):
    """Rational reconstruction of x mod Mtot (Wang): (num, den) with |num|, den < sqrt(Mtot/2), or None."""
    bound = math.isqrt(Mtot // 2)
    r0, r1 = Mtot, x % Mtot; t0, t1 = 0, 1
    while r1 > bound:
        qq = r0 // r1; r0, r1 = r1, r0 - qq * r1; t0, t1 = t1, t0 - qq * t1
    if t1 == 0 or abs(t1) > bound: return None
    if t1 < 0: t1, r1 = -t1, -r1
    return r1, t1

def reconstruct_operator(residues, primes, cells, es):
    """residues: list over primes of (len(es), ncell) int64 arrays -> {(b, j, e): integer coefficient} primitive."""
    from math import gcd
    X, Mtot = crt_pair(residues, primes); fails = 0; num = {}; den_l = 1
    for t, e in enumerate(es):
        for c, bj in enumerate(cells):
            x = int(X[t, c])
            if x == 0: continue
            rr = ratrec(x, Mtot)
            if rr is None: fails += 1; rr = ((x - Mtot) if x > Mtot // 2 else x, 1)
            num[(bj[0], bj[1], e)] = rr; den_l = den_l * rr[1] // gcd(den_l, rr[1])
    u = {k: n * (den_l // d) for k, (n, d) in num.items()}
    g = 0
    for v in u.values(): g = gcd(g, abs(v))
    if g > 1: u = {k: v // g for k, v in u.items()}
    return u, fails

def to_sage(u):
    """{(b, j, e): c} -> {(b, j): Laurent polynomial over ZZ}."""
    from sage.all import LaurentPolynomialRing, ZZ
    Rq = LaurentPolynomialRing(ZZ, 'q'); cells = {}
    for (b, j, e), c in u.items(): cells[(b, j)] = cells.get((b, j), Rq(0)) + c * Rq.gen() ** e
    return Rq, cells

def annihilates_exactly(u, seq_polys):
    """Exact check over Z: sum_{b,j} u_{bj}(q) q^{jk} s(k+b) = 0 for every window k of the honest sequence."""
    Rq, cells = to_sage(u); q = Rq.gen(); r = max(b for (b, _) in cells)
    S = [Rq(d) for d in seq_polys]
    for k in range(len(S) - r):
        acc = Rq(0)
        for (b, j), ub in cells.items(): acc += ub * q ** (j * k) * S[k + b]
        if acc != 0: return False, k
    return True, len(S) - r

def laurent_extension_ok(u, C_polys, steps=12):
    """rec_C oracle: extending the honest C(k) with the candidate must stay in Z[q, 1/q] (spurious fits break at once)."""
    from sage.all import PolynomialRing, QQ, ZZ
    Rq, cells = to_sage(u); q = Rq.gen(); r = max(b for (b, _) in cells); P = PolynomialRing(QQ, 'q')
    C = [Rq(d) for d in C_polys]
    for m in range(len(C) - r, len(C) - r + steps):
        a = [Rq(0) for _ in range(r + 1)]
        for (b, j), ub in cells.items(): a[b] += ub * q ** (j * m)
        rhs = -sum(a[b] * C[m + b] for b in range(r))
        if a[r] == 0: return False
        sh = min(a[r].exponents()); dn = P(a[r] * q ** (-sh)); shn = min(rhs.exponents()) if rhs != 0 else 0; nu = P(rhs * q ** (-shn))
        quo, rem = nu.quo_rem(dn)
        if rem != 0 or any(c.denominator() != 1 for c in quo.coefficients()): return False
        C.append(Rq(quo) * q ** (shn - sh))
    return True


# ----------------------------------------------------------------------------------------------------------------------
# knot data
# ----------------------------------------------------------------------------------------------------------------------
def load_J(knot):
    """Honest J values {e: c} (Laurent dicts) for N = 1..NJ from out/<knot>_cjones.json (or the ladder copy), and the
    braid/plat description for the skein engine."""
    from import_cache import parse
    from jdb import JDB
    db = JDB(); J = db.honest(knot)
    if J:
        meta = db.knot_meta(knot) or {}
        return J, (meta.get('word'), meta.get('strands'), meta.get('route'))
    for path in ('out/%s_cjones.json' % knot, 'out/ladder/%s_cjones.json' % knot):
        if os.path.exists(path): break
    else: raise FileNotFoundError("no J values for %s" % knot)
    d = json.load(open(path)); vals = d['values']; NJ = max(int(k) for k in vals)
    J = [parse(vals[str(N)]['J_normalised_q']) for N in range(1, NJ + 1)]
    return J, (d.get('word'), d.get('strands'), d.get('route'))

def knot_word(knot, meta):
    """(word, strands, route, extra) for the skein engine, where extra carries the plat pairings and the diagram writhe of
    a general 2b-plat presentation: the presentation recorded with the values, else the two-bridge plat."""
    word, strands, route = meta[0], meta[1], meta[2]
    extra = {}
    if route == 'plat2b':
        from jdb import JDB
        m = JDB().knot_meta(knot) or {}
        extra = {'bottom': [list(x) for x in np.asarray(m['plat_bottom']).reshape(-1, 2)],
                 'top': [list(x) for x in np.asarray(m['plat_top']).reshape(-1, 2)], 'writhe': int(m['writhe'])}
    if word:
        w = [int(x) for x in (word.split() if isinstance(word, str) else word)]
        return w, int(strands or 3), route or 'markov', extra
    import modjones as mj
    pq = mj.BRIDGE[knot]; return mj.plat_word(mj.cont_frac_odd(*pq)), 4, 'plat', extra

def engine_points_task(args):
    """Pool task: J(N)|_q for N in (nmin, nmax] at a chunk of Kauffman points with the skein engine."""
    knot, word, m, route, p, apts, nmin, nmax = args[:8]; extra = args[8] if len(args) > 8 else {}
    import modjones as mj
    out = mj.jones_at_points(word, m, route, p, apts, nmax, nmin=nmin, **extra)
    return p, apts, out

def J_at_points(knot, J, meta, p, apts, nmax, procs, cache_dir=None, verbose=True, chunk=48):
    """J(N)|_q for N = 1..nmax at the points q = a^-4: honest values evaluated exactly for N <= NJ, the skein engine for
    the rest.  Engine values live in the HDF5 store per knot and prime as a matrix (colours x points) padded with -1
    where a point's colours have not been computed yet, so points with different colour counts coexist; cached points
    are reused, extended to more colours where needed (each colour is independent), never recomputed; new points are
    appended.  The engine's cost per chunk is overhead-bound below ~100 points, so chunks of ~48 cost little more than 1."""
    from jdb import JDB
    db = JDB(); q = pow_mod(apts, p - 1 - 4, p); NJ = len(J); K = apts.shape[0]
    out = np.zeros((nmax, K), dtype=np.int64); out[:NJ] = eval_laurent(J, q, p)[:nmax]
    if nmax <= NJ: return q, out
    ca, cJ = db.points(knot, p)
    if ca is None: ca, cJ = np.zeros(0, dtype=np.int64), np.zeros((0, 0), dtype=np.int64)
    rows = max(nmax, cJ.shape[0])
    if cJ.shape[0] < rows:                                   # pad the store matrix to the requested colours
        pad = np.full((rows, cJ.shape[1]), -1, dtype=np.int64); pad[:cJ.shape[0]] = cJ; cJ = pad
    have = {int(a): i for i, a in enumerate(ca)}
    valid = np.where((cJ < 0).any(axis=0), (cJ < 0).argmax(axis=0), rows) if cJ.shape[1] else np.zeros(0, dtype=np.int64)   # known colours per point
    import modjones as mj
    if mj.MJ_BACKEND == 'mlx': procs = 1; chunk = max(chunk, 256)            # one process owns the GPU; chunk cost is overhead-bound
    word, m, route, extra = knot_word(knot, meta)
    def run(tasks):
        if procs <= 1 or len(tasks) == 1: return [engine_points_task(t) for t in tasks]
        from multiprocessing import get_context
        with get_context('fork').Pool(min(procs, len(tasks))) as pool: return list(pool.imap_unordered(engine_points_task, tasks))
    changed = False
    # cached points short of colours: extend from their own known count (grouped by that count)
    short = {}
    for i in range(K):
        a = int(apts[i])
        if a in have and valid[have[a]] < nmax: short.setdefault(int(valid[have[a]]), []).append(a)
    for n0, pts in short.items():
        t0 = time.time(); pts = np.array(pts, dtype=np.int64)
        for _, a_c, J_c in run([(knot, word, m, route, p, pts[s:s + chunk], n0, nmax, extra) for s in range(0, len(pts), chunk)]):
            cols = [have[int(a)] for a in a_c]; cJ[n0:nmax, cols] = J_c[n0:nmax]
        changed = True
        if verbose: print("  %s: skein engine J(%d..%d) at %d cached points, p=%d: %.0fs" % (knot, n0 + 1, nmax, len(pts), p, time.time() - t0), flush=True)
    missing = [i for i in range(K) if int(apts[i]) not in have]
    if missing:
        t0 = time.time(); ma = apts[missing]
        res = run([(knot, word, m, route, p, ma[s:s + chunk], NJ, nmax, extra) for s in range(0, len(ma), chunk)])
        new_a = np.concatenate([r[1] for r in res]); new_J = np.full((rows, new_a.shape[0]), -1, dtype=np.int64)
        new_J[:nmax] = np.concatenate([r[2] for r in res], axis=1)[:nmax]
        new_J[:NJ] = eval_laurent(J, pow_mod(new_a, p - 1 - 4, p), p)[:nmax]
        ca = np.concatenate([ca, new_a]); cJ = np.concatenate([cJ, new_J], axis=1) if cJ.shape[1] else new_J
        have = {int(a): i for i, a in enumerate(ca)}; changed = True
        if verbose: print("  %s: skein engine J(%d..%d) at %d points, p=%d: %.0fs" % (knot, NJ + 1, nmax, len(ma), p, time.time() - t0), flush=True)
    if changed:
        db.put_points(knot, p, ca, cJ, seed=1, backend=mj.MJ_BACKEND, route=route, word=word)
        db.log(event='engine_points', knot=knot, prime=p, nmax=int(nmax), npoints=int(ca.shape[0]), backend=mj.MJ_BACKEND)
    for i in range(K): out[NJ:, i] = cJ[NJ:nmax, have[int(apts[i])]]
    assert (out[NJ:] >= 0).all()
    return q, out


# ----------------------------------------------------------------------------------------------------------------------
# detection: the corner (order, degree) by kernel dimensions at two points
# ----------------------------------------------------------------------------------------------------------------------
def corner_search(seq2, p, max_order, max_degree, verbose=True):
    """seq2: (nvals, 2) values of the sequence at two points.  Finds the first box whose kernel is a LINE, scanning
    orders upward and, within an order, degrees upward.

    A kernel of dimension > 1 is not a corner: the Ore algebra over the rational function field is a left principal
    ideal domain, so two independent annihilators of the same order force the minimal one to have LOWER order and
    HIGHER degree -- outside the box being looked at.  Cutting the degree window short is what manufactures such boxes
    (6_3's (8, 31) dim-2 corner came of stopping at degree 36; scanning further gives (7, 38) with dimension 1).  So a
    dim > 1 box is recorded and the search goes on; only the data horizon ends it.

    Within an order the dimension is non-decreasing in the degree, because a wider box contains the narrower one.  So
    one test at the widest degree the data allows settles the whole order when it comes back empty, and otherwise a
    binary search finds the smallest degree that holds anything -- a few tests per order instead of hundreds.

    Returns (corner or None, proved_empty, gaps, multi)."""
    nvals = seq2.shape[0]; proved, gaps, multi = [], [], []
    cap = max_degree if max_degree > 0 else nvals

    def dim_at(r, d):
        cells = [(b, j) for b in range(r + 1) for j in range(d + 1)]; W = nvals - r
        Ms = point_matrices(seq2, cells, corner_search.q, p, W)
        a, b = (nullspace_mod(Ms[i], p).shape[0] for i in range(2))
        return a if a == b else None

    for r in range(1, max_order + 1):
        hi = min(cap, (nvals - r - MARGIN) // (r + 1) - 1)
        if hi < 1:
            gaps.append((r, 1, (r + 1) * 2 + r + MARGIN)); continue
        if hi < cap: gaps.append((r, hi + 1, (r + 1) * (hi + 2) + r + MARGIN))   # the data stops here, not the box
        top = dim_at(r, hi)
        if top is None: gaps.append((r, hi, 'point disagreement')); continue
        if top == 0:
            proved.append((r, hi)); continue
        lo = 1
        while lo < hi:                                   # smallest degree that holds anything
            mid = (lo + hi) // 2
            dm = dim_at(r, mid)
            if dm is None: gaps.append((r, mid, 'point disagreement')); break
            if dm >= 1: hi = mid
            else: lo = mid + 1
        else:
            dm = dim_at(r, lo)
            if dm == 1:
                if verbose: print("  corner: order %d, degree %d, kernel dim 1 (orders %s empty)" % (r, lo, proved), flush=True)
                return (r, lo, 1), proved, gaps, multi
            multi.append((r, lo, dm))
            if verbose: print("  order %d, degree %d: kernel dimension %s, so the minimal operator has lower order and"
                              " higher degree: continuing" % (r, lo, dm), flush=True)
    return None, proved, gaps, multi

# ----------------------------------------------------------------------------------------------------------------------
# extraction at points: nullspaces, normalisation, interpolation
# ----------------------------------------------------------------------------------------------------------------------
def minimal_vector(B, cells, p):
    """Translate slack: if the cells leave room above the operator's true qN-degree, x T, x^2 T, ... are kernel elements
    too (x = qN acts as a left multiple).  The minimal element is the kernel vector vanishing on the top j-layers of the
    cells; peel layers (per b the highest remaining j) until the kernel is one-dimensional.  B: (dim, ncell) -> (ncell,)
    or None (dimension does not reach 1: a genuinely larger kernel, e.g. an amphichiral pair)."""
    if B.shape[0] == 1: return B[0]
    order = max(b for (b, _) in cells); jmax = {b: max(j for (bb, j) in cells if bb == b) for b in range(order + 1)}
    layer = np.array([jmax[b] - j for (b, j) in cells]); t = 0
    while B.shape[0] > 1 and t <= layer.max():
        S = B[:, layer <= t] % p                                 # (dim, m): combinations y with y S = 0
        Y = nullspace_mod(np.ascontiguousarray(S.T), p)          # (dim', dim)
        if Y.shape[0] == 0: return None
        B = Y @ B % p; t += 1
    return B[0] if B.shape[0] == 1 else None

def ref_candidates(basis, cells, p):
    """Reference cells for normalisation, in order of preference: corners of the (b, j) support (extreme j first, then
    extreme b), nonzero in the kernel vector.  Only a MONOMIAL cell gives Laurent ratios u_c / u_ref (the monomial-corner
    lesson); that cannot be seen at a point, so the extraction tries the candidates in turn until the interpolation of
    the ratios extends to spare points."""
    order = max(b for (b, _) in cells); jmax = max(j for (_, j) in cells); jmin = min(j for (_, j) in cells)
    pref = sorted(range(len(cells)), key=lambda c: (-max(cells[c][1] - jmin, jmax - cells[c][1]), -max(cells[c][0], order - cells[c][0]), cells[c]))
    out = [c for c in pref if basis[c] % p]
    if not out: raise RuntimeError("kernel vector vanishes on every cell")
    return out

def pick_ref(basis, cells, p): return ref_candidates(basis, cells, p)[0]

def best_reference(p, qg, V, cands, cells, verbose=True, nwit=3, hold=24):
    """Choose the reference cell by MEASURING it rather than by its position.  This is the default: on 8_2 it found a
    reference needing a degree-136 denominator and finished in 146 s, where taking the first positional candidate and
    clearing whatever denominator it carried had not converged at 681 points per prime.  Normalising the kernel vector by cell c
    makes every other cell the ratio u_x / u_c, which is a Laurent polynomial exactly when u_c is a monomial -- and that
    cannot be read off the box, only measured.  So for each candidate a few witness ratios are rationally reconstructed
    from the values at the points and verified on held-out ones: a monomial reference gives denominators of degree 0,
    and the candidate with the smallest denominator wins."""
    from sage.all import GF, PolynomialRing
    R = PolynomialRing(GF(p), 'x'); x = R.gen(); n = qg.shape[0]; fit = n - hold
    if fit < 12: return cands[0], None
    ncell = V.shape[1]; step = max(1, ncell // 11)
    best = (cands[0], None)
    for c in cands:
        col = V[:, c] % p
        if int((col != 0).sum()) < n - 2: continue
        Y = V * inv_mod(np.where(col == 0, 1, col), p)[:, None] % p
        wit = [w for w in range(0, ncell, step) if w != c and np.count_nonzero(Y[:, w]) > 0.9 * n][:nwit]
        degs = []
        for w in wit:
            pts = [(int(qg[i]), int(Y[i, w])) for i in range(fit)]
            try:
                num, den = R.lagrange_polynomial(pts).rational_reconstruction(R.prod(x - aa for aa, _ in pts), fit // 2 - 1, fit // 2 - 1)
            except Exception: continue
            if all(den(int(qg[i])) != 0 and num(int(qg[i])) == Y[i, w] * den(int(qg[i])) for i in range(fit, n)):
                degs.append(int(den.degree()))
        if not degs: continue
        score = max(degs)
        if best[1] is None or score < best[1]: best = (c, score)
        if score == 0: break
    if verbose:
        print("  measured reference (b, j) = %s: witness denominators of degree %s" % (cells[best[0]], best[1]), flush=True)
    return best

def solve_points_task(args):
    """Pool task: RAW kernel vectors at a chunk of points, on the common scaling that the shared pivot profile fixes.
    Normalising by a reference cell happens in the caller, which may first measure which cell to use."""
    p, q, seq, cells, nrows = args[:5]
    B, alive = batched_nullspace(point_matrices(seq, cells, q, p, nrows), p)
    v = np.zeros((q.shape[0], len(cells)), dtype=np.int64)
    if B.shape[1] == 1: v[:] = B[:, 0, :]        # batched_nullspace fixes one pivot profile, so the scaling is common
    else: alive[:] = False
    return p, q, v, alive, B.shape[1]

def clear_denominator(p, qg, Y, ref, hold=24, verbose=True, nwit=8, nkeep=4):
    skip = ref if isinstance(ref, (set, frozenset)) else {ref}
    """When no cell of the operator is a monomial, the ratios u_c / u_ref are rational functions and no band fits.
    Reconstruct their common denominator D (u_ref up to a unit and the content) by rational reconstruction of a few
    witness cells (Cauchy interpolation, verified on held-out points), and multiply it out: (Y * D(q)) is then made of
    Laurent polynomials.  Returns (Y cleared, deg D, D as int list) or None."""
    from sage.all import GF, PolynomialRing, lcm
    R = PolynomialRing(GF(p), 'x'); x = R.gen(); n = qg.shape[0]; fit, held = n - hold, hold
    if fit < 8: return None
    ncell = Y.shape[1]; step = max(1, ncell // (nwit + 1))
    witness = [c for c in range(0, ncell, step) if c not in skip and np.count_nonzero(Y[:, c]) > 0.9 * n][:nwit]
    D = R(1); used = 0
    for c in witness:
        pts = [(int(qg[i]), int(Y[i, c])) for i in range(fit)]
        F = R.lagrange_polynomial(pts); M = R.prod(x - a for a, _ in pts)
        try: num, den = F.rational_reconstruction(M, fit // 2 - 1, fit // 2 - 1)
        except Exception: continue
        okh = all(den(int(qg[i])) != 0 and num(int(qg[i])) == Y[i, c] * den(int(qg[i])) for i in range(fit, n))
        if not okh: continue
        D = lcm(D, den.monic()); used += 1
        if used >= nkeep: break
    if used == 0: return None
    Dv = np.array([int(D(int(g))) for g in qg], dtype=np.int64)
    if verbose: print("  p=%d: common denominator of degree %d cleared (%d witness cells verified on %d held-out points)" % (p, D.degree(), used, held), flush=True)
    return Y * Dv[:, None] % p, int(D.degree())

class KernelNotALine(RuntimeError):
    """The box holds a whole module, not one operator: the bounds are wrong and must be adapted, not worked around."""
    def __init__(self, dim): super().__init__("kernel dimension %d at a point" % dim); self.dim = dim

def support_cells(seq_at, cells, p, nrows, npts=4, verbose=True):
    """The cells the operator actually occupies.  A cell whose coefficient is a nonzero Laurent polynomial cannot vanish
    at several independent points, so the cells that are zero in the kernel vector at all of them are zero in the
    operator.  Restricting to this support matters twice over: it shrinks the system, and it makes the reference cell a
    corner of the real Newton polygon (hence a monomial, whose ratios stay Laurent) instead of a corner of the box."""
    q, seq = seq_at(p, npts)
    live = np.zeros(len(cells), dtype=bool)
    for i in range(min(npts, q.shape[0])):
        B = nullspace_mod(point_matrices(seq[:, i:i + 1], cells, q[i:i + 1], p, nrows)[0], p)
        if B.shape[0] != 1: return None
        live |= (B[0] % p) != 0
    keep = [c for c in range(len(cells)) if live[c]]
    if verbose and len(keep) < len(cells):
        print("  support: %d of %d cells carry the operator" % (len(keep), len(cells)), flush=True)
    return keep

def extract(knot, seq_at, cells, primes, band, procs, verbose=True, label='', nrows=None, ref_mode='corner'):
    """The annihilator of the sequence inside the given cells, which must be a line at a point.

    A kernel of dimension > 1 is never extracted from: the Ore algebra over the rational function field is a left
    principal ideal domain, so two independent annihilators of the same order force the minimal operator to have LOWER
    order and HIGHER degree, outside the box.  Picking an element of such a box returns a non-minimal operator (6_3's
    (8, 31) box gives a 35394-monomial generator where the answer is the 8988-monomial operator at (7, 38)).  The cure
    is to adapt the bounds -- widen the degree window, and the data behind it -- which is what the callers do."""
    nrows = nrows or len(cells) + NUSE_EXTRA
    dim = probe_dim(seq_at, cells, primes[0], nrows)
    if dim > 1: raise KernelNotALine(dim)
    keep = support_cells(seq_at, cells, primes[0], nrows, verbose=verbose)
    if keep and len(keep) < len(cells): cells = [cells[c] for c in keep]
    return extract_one(knot, seq_at, cells, primes, band, procs, verbose, label, nrows, ref_mode)

def probe_dim(seq_at, cells, p, nrows):
    q, seq = seq_at(p, 2)
    return nullspace_mod(point_matrices(seq[:, :1], cells, q[:1], p, nrows)[0], p).shape[0]

def extract_one(knot, seq_at, cells, primes, band, procs, verbose=True, label='', nrows=None, ref_mode='corner'):
    """seq_at(p, npts) -> (q (npts,), seq (n, npts)) at fresh points for the prime; cells: list of (b, j).
    Returns ({(b, j, e): c} primitive integer operator, info)."""
    ncell = len(cells); order = max(b for (b, _) in cells); nrows = nrows or ncell + NUSE_EXTRA
    ELO, EHI = band; ref = None; refs = None; fails = 0; band0 = band; clear = False; clear_tries = 0
    while True:
        es = list(range(ELO, EHI + 1)); npts = len(es) + 8
        if npts > MAX_POINTS:
            # a band this wide means the ratios are not Laurent: the reference cell is not a monomial; try the next one,
            # and when the candidates run out fall back to the adjugate slice of the whole kernel
            if refs is None or len(refs) <= 1: raise RuntimeError("band exceeds %d points with every reference cell" % MAX_POINTS)
            refs = refs[1:]; ref = refs[0]; ELO, EHI = band0; es = list(range(ELO, EHI + 1)); npts = len(es) + 8; fails = 0
            if verbose: print("  switching the reference cell to (b, j) = %s" % (cells[ref],), flush=True)
        if verbose: print("  %s: %d cells, %d windows, band [%d, %d] (%d points per prime), primes %s" % (label, ncell, nrows, ELO, EHI, npts, primes), flush=True)
        residues = []; t0 = time.time(); widen = False
        for p in primes:
            q, seq = seq_at(p, int(npts * 1.15) + 8)
            if seq.shape[0] < nrows + order: raise ValueError("need %d colours at the points, have %d" % (nrows + order, seq.shape[0]))
            K = 16; tasks = [(p, q[s:s + K], seq[:, s:s + K], cells, nrows) for s in range(0, q.shape[0], K)]
            from multiprocessing import get_context
            qs, vs = [], []
            with get_context('fork').Pool(min(procs, len(tasks))) as pool:
                for _, qc, vc, alive, kdim in pool.imap_unordered(solve_points_task, tasks):
                    if kdim != 1: raise KernelNotALine(kdim)
                    qs.append(qc[alive]); vs.append(vc[alive])
            qg = np.concatenate(qs); V = np.concatenate(vs)
            if qg.shape[0] < npts: raise RuntimeError("only %d/%d good points at p=%d" % (qg.shape[0], npts, p))
            if ref is None:
                cands = ref_candidates(V[0], cells, p)
                if ref_mode == 'measured':
                    ref, sc = best_reference(p, qg, V, cands[:16], cells, verbose)
                    # a reference measured to give Laurent ratios (denominator degree 0) is a monomial of the operator:
                    # there is then nothing to gain from switching, and every switch throws the band away and restarts
                    refs = [ref] if sc == 0 else [ref] + [c for c in cands if c != ref]
                else:
                    refs = cands; ref = refs[0]
                    if verbose: print("  reference cell (b, j) = %s" % (cells[ref],), flush=True)
                if ref_mode == 'rational': clear = True
            keep = V[:, ref] % p != 0
            qg = qg[keep]; V = V[keep]
            if qg.shape[0] < npts: raise RuntimeError("the reference cell vanishes at too many points at p=%d" % p)
            Y = V * inv_mod(V[:, ref], p)[:, None] % p
            if clear:
                cl = clear_denominator(p, qg, Y, ref, verbose=verbose)
                if cl is None:
                    if verbose: print("  p=%d: denominator reconstruction failed" % p, flush=True)
                    widen = True; fails += 1; break
                Y, degD = cl
                if degD > EHI - band0[1]:           # first time (or a larger denominator): make room for the numerators
                    ELO, EHI = band0[0] - degD, band0[1] + degD; widen = 'reset'; break
            X, ok = vandermonde_solve(qg[:npts], Y[:npts], es, p)
            if not ok and not clear and fails >= 1:
                # The ratios are not Laurent with this reference cell, which means it is not a monomial of the operator:
                # reconstruct the denominator they share and clear it.  That reconstruction needs about twice its own
                # degree in points, and the degree can run into the hundreds, so a failure here means too few points --
                # widen hard and try the SAME reference again before giving up on it.
                cl = clear_denominator(p, qg, Y, ref, verbose=verbose)
                if cl is not None:
                    clear = True; _, degD = cl; ELO, EHI = band0[0] - degD, band0[1] + degD; widen = 'reset'; fails = 0; break
                if clear_tries < 3:
                    clear_tries += 1; w = (EHI - ELO); ELO, EHI = ELO - w, EHI + w; widen = True
                    if verbose: print("  p=%d: the denominator does not fit in %d points: doubling the band" % (p, npts), flush=True)
                    break
            if not ok:
                fails += 1
                if fails >= 3 and refs is not None and len(refs) > 1:
                    # this reference cell is hopeless: next candidate, band and denominator state reset
                    refs = refs[1:]; ref = refs[0]; ELO, EHI = band0; fails = 0; clear = False; clear_tries = 0
                    if verbose: print("  p=%d: interpolation keeps failing: switching the reference cell to (b, j) = %s" % (p, cells[ref]), flush=True)
                    widen = 'reset'; break
                if verbose: print("  p=%d: interpolation does not extend to the spare points: widening the band" % p, flush=True)
                widen = True; break
            residues.append(X)
            if verbose: print("  p=%d: %d points solved and interpolated (%.0fs)" % (p, npts, time.time() - t0), flush=True)
        if not widen:
            u, fails = reconstruct_operator(residues, primes, cells, es)
            supp = [e for (_, _, e) in u]
            if u and min(supp) >= ELO + GUARD and max(supp) <= EHI - GUARD and fails == 0: break
            if verbose: print("  support [%d, %d] touches the band guard or %d rational reconstructions failed: widening" % (min(supp) if supp else 0, max(supp) if supp else 0, fails), flush=True)
        if widen == 'reset': continue
        # with a reference known to be a monomial the only thing missing is width, so grow faster than the cautious step
        w = max(16, int(len(es) * (0.45 if (refs is not None and len(refs) == 1) else 0.25)))
        ELO, EHI = ELO - w, EHI + w
    info = {'band': [ELO, EHI], 'points_per_prime': npts, 'primes': primes, 'ref': cells[ref], 'terms': len(u),
            'denominator_cleared': clear, 'ref_mode': ref_mode}
    return u, info


# ----------------------------------------------------------------------------------------------------------------------
# drivers
# ----------------------------------------------------------------------------------------------------------------------
def habiro_C_exact(J):
    """Exact Habiro coefficients (Laurent dicts) from honest J values."""
    from sage.all import LaurentPolynomialRing, ZZ, PolynomialRing, QQ
    Rq = LaurentPolynomialRing(ZZ, 'q'); q = Rq.gen(); P = PolynomialRing(QQ, 'q')
    Js = [Rq(d) for d in J]; C = []
    for k in range(len(Js)):
        N = k + 1; A = q ** N + q ** (-N); pr = Rq(1); s = Rq(0)
        for kk in range(k): s += C[kk] * pr; pr *= (A - q ** (kk + 1) - q ** (-(kk + 1)))
        num = Js[k] - s; sh = min(pr.exponents()); dn = P(pr * q ** (-sh)); shn = min(num.exponents()) if num != 0 else 0
        quo, rem = P(num * q ** (-shn)).quo_rem(dn); assert rem == 0 and all(c.denominator() == 1 for c in quo.coefficients()), "C(%d) not Laurent" % k
        C.append(Rq(quo) * q ** (shn - sh))
    return [dict((int(e), int(c)) for e, c in d.dict().items()) for d in C]

def cmd_recC(a):
    J, meta = load_J(a.knot); NJ = len(J)
    stored = max([v[0] for v in points_status(a.knot, PRIMES[:1]).values()] or [0])
    nmax = max(a.nmax, NJ, stored)          # start from the colours the store already holds, not from the honest count
    print("%s: %d honest J values%s" % (a.knot, NJ, '' if nmax == NJ else ', skein engine to N=%d' % nmax), flush=True)
    t0 = time.time(); C_exact = habiro_C_exact(J); print("  exact C(0..%d) in %.0fs" % (NJ - 1, time.time() - t0), flush=True)
    p = PRIMES[0]
    # Detection needs two points only, so when the search runs out of colours the next block is computed for THOSE two
    # points and the search repeats; the full point set is extended later, once there is a corner worth extracting.
    while True:
        apts = points_for(a.knot, p, 2 if nmax == NJ else max(2, a.points), nmax)[:2]
        q, Jp = J_at_points(a.knot, J, meta, p, apts, nmax, a.procs)
        Cp = habiro_C_at(Jp, q, p); corner_search.q = q
        corner, proved, gaps, multi = corner_search(Cp, p, a.max_order, a.max_degree)
        if corner is not None or not a.grow: break
        need = min((g[2] for g in gaps if isinstance(g[2], int)), default=0)
        if need <= nmax or need > a.max_colours:
            print("  colour-limited: the next untested box needs %d colours%s" % (need, '' if need <= a.max_colours else
                  " (beyond the --max-colours cap of %d)" % a.max_colours), flush=True); break
        step = max(need + 20, int(nmax * 1.25))
        print("  colour-limited at %d colours: the next untested box needs %d; growing the two search points to %d"
              % (nmax, need, step), flush=True)
        t1 = time.time(); nmax = step
        J_at_points(a.knot, J, meta, p, points_for(a.knot, p, 2, nmax)[:2], nmax, a.procs, verbose=False)
        print("  grown to %d colours (%.0fs)" % (nmax, time.time() - t1), flush=True)
    if corner is None:
        print("  no rec_C with a one-dimensional kernel within order <= %d%s; orders proved empty %s" % (
            a.max_order, '' if a.max_degree <= 0 else ', degree <= %d' % a.max_degree, proved))
        if multi:
            need = min((g[2] for g in gaps if isinstance(g[2], int)), default=0)
            print("  boxes with a higher-dimensional kernel: %s; the minimal operator sits at a lower order and a degree"
                  " the data cannot reach yet (%d colours would test the next one)" % (multi, need))
        elif gaps: print("  data gaps %s" % gaps[:6])
        return
    r, d, dim = corner
    cells = [(b, j) for b in range(r + 1) for j in range(d + 1)]
    full_rows = min(nmax - r, len(cells) + NUSE_EXTRA)
    # The corner is a rectangle, but the operator occupies only part of it, and it is the occupied part that decides how
    # many windows the system needs -- hence how many colours EVERY point must be carried to, which is the whole cost of
    # the extraction.  The two search points already reach far enough to see the support, so it is found here, before
    # anything is sized: 8_5's box of 703 cells holds an operator on 392 of them, which is the difference between
    # needing 781 colours at every point and needing about 470.
    live = np.zeros(len(cells), dtype=bool); ok = True
    for i in range(min(2, q.shape[0])):
        B = nullspace_mod(point_matrices(Cp[:, i:i + 1], cells, q[i:i + 1], p, full_rows)[0], p)
        if B.shape[0] != 1: ok = False; break
        live |= (B[0] % p) != 0
    if ok and 0 < int(live.sum()) < len(cells):
        cells = [cells[c] for c in range(len(cells)) if live[c]]
        print("  support: %d of %d cells carry the operator" % (len(cells), (r + 1) * (d + 1)), flush=True)
    nrows_fit = min(nmax - r, len(cells) + NUSE_EXTRA)
    nmax_fit = min(nmax, nrows_fit + r + 2)
    if nmax_fit < nmax: print("  the extraction needs %d colours per point, not %d" % (nmax_fit, nmax), flush=True)
    def seq_at(pp, npts):
        ap = points_for(a.knot, pp, npts, nmax_fit); qq, Jq = J_at_points(a.knot, J, meta, pp, ap, nmax_fit, a.procs)
        return qq, habiro_C_at(Jq, qq, pp)
    u, info = extract(a.knot, seq_at, cells, PRIMES[:a.primes], (-a.band, a.band), a.procs, label='rec_C(%s) order %d degree %d' % (a.knot, r, d),
                      nrows=nrows_fit, ref_mode=a.ref_mode)
    ok, nwin = annihilates_exactly(u, C_exact); lau = ok and laurent_extension_ok(u, C_exact)
    print("  rec_C(%s): order %d, qk-degree %d, %d q-monomials; annihilates all %d honest C windows: %s; Laurent extension: %s; %.0fs" % (a.knot, r, d, len(u), nwin, ok, lau, time.time() - t0), flush=True)
    os.makedirs('out/qholo', exist_ok=True)
    json.dump({'knot': a.knot, 'kind': 'C', 'order': r, 'degree': d, 'cells': [[b, j, e, c] for (b, j, e), c in sorted(u.items())], 'valid': bool(ok and lau), 'info': info, 'n_values': NJ}, open('out/qholo/%s_recC.json' % a.knot, 'w'))
    from jdb import JDB; JDB().put_op(a.knot, 'C', u, valid=bool(ok and lau), n_values=NJ, info=info, certificates={'annihilates_windows': nwin, 'laurent_extension': bool(lau)})
    print("  -> out/qholo/%s_recC.json (valid: %s)" % (a.knot, ok and lau))

def load_recC(knot):
    d = json.load(open('out/qholo/%s_recC.json' % knot)); assert d['valid'], "rec_C(%s) is not certified" % knot
    cells = {}
    for b, j, e, c in d['cells']: cells.setdefault((b, j), {})[e] = c
    return d['order'], cells

def cmd_ahat(a):
    J, meta = load_J(a.knot); NJ = len(J)
    if a.order and a.qdeg: cells = [(b, j) for b in range(a.order + 1) for j in range(a.qdeg + 1)]; order = a.order
    else:
        from knotcells import apoly, cells_for, jones_orientation, L, M
        Ared = apoly(a.knot); order = Ared.degree(L) + 1; dM2 = Ared.degree(M) // 2 + a.margin_extra
        jf = 'out/%s_cjones.json' % a.knot if os.path.exists('out/%s_cjones.json' % a.knot) else 'out/ladder/%s_cjones.json' % a.knot
        orient = a.orient if a.orient != 'auto' else (jones_orientation(a.knot, jf) or 'plain')
        cells, _, _ = cells_for(Ared, dM2, orient == 'mirror')
        print("%s: SkeinA cells: order %d, margin %d, %d cells, orientation %s" % (a.knot, order, dM2, len(cells), orient), flush=True)
    rec = load_recC(a.knot) if os.path.exists('out/qholo/%s_recC.json' % a.knot) else None
    t0 = time.time()
    def make_seq_at(cells):
        nrows = len(cells) + NUSE_EXTRA; nmax = nrows + order + 2; mmax = 2 * nmax + 4
        if nmax > NJ and rec is None: raise ValueError("%d colours needed at the points, %d honest values and no certified rec_C" % (nmax, NJ))
        def seq_at(p, npts):
            ap = points_for(a.knot, p, npts, nmax); q = pow_mod(ap, p - 1 - 4, p); Jq = eval_laurent(J, q, p)
            if nmax <= NJ: return q, Jq
            Cq = habiro_C_at(Jq, q, p); Cq = extend_C_at(Cq, rec, q, p, nmax); return q, J_from_C_at(Cq, q, p, nmax)
        return seq_at, nrows, nmax
    if a.margin_auto and not (a.order and a.qdeg):
        # The content margin is a bound like any other, and deg_{M^2} A is only an estimate of it: scan the margin from
        # below and take the SMALLEST box whose kernel at a point is a line.  Too small a box has no kernel; too large a
        # box holds a module -- every q^N-multiple of the operator fits, so the dimension grows with the margin (9_1 is
        # already at dimension 7 with the estimated margin) -- and any element picked out of it is non-minimal.
        first = None; chosen = None; hi = dM2 + 60
        for m in range(max(0, a.margin_extra), hi + 1):
            cells, _, _ = cells_for(Ared, m, orient == 'mirror'); seq_at, nrows, nmax = make_seq_at(cells)
            q, seq = seq_at(PRIMES[0], 2); dim = nullspace_mod(point_matrices(seq[:, :1], cells, q[:1], PRIMES[0], nrows)[0], PRIMES[0]).shape[0]
            if dim or m % 8 == 0: print("  margin %d: %d cells, kernel dimension %d at a point" % (m, len(cells), dim), flush=True)
            if dim == 1: chosen = m; break
            if dim > 1 and first is None: first = (m, dim)
        if chosen is None: raise RuntimeError("no margin up to %d gives a one-dimensional kernel%s" % (hi, '' if first is None else "; the smallest with a kernel is %d at dimension %d" % first))
        dM2 = chosen; cells, _, _ = cells_for(Ared, dM2, orient == 'mirror')
    seq_at, nrows, nmax = make_seq_at(cells)
    if nmax > NJ: print("  %d honest J values; colours to %d from rec_C(%s) (order %d) at the points" % (NJ, nmax, a.knot, rec[0]), flush=True)
    qdeg = max(j for (_, j) in cells); span = 8 * (qdeg + 1); band = (-(2 * span) // 3 - GUARD, span // 3 + GUARD) if not a.band else tuple(a.band)
    u, info = extract(a.knot, seq_at, cells, PRIMES[:a.primes], band, a.procs, label='Ahat(%s)' % a.knot, ref_mode=a.ref_mode)
    ok, nwin = annihilates_exactly(u, J)
    print("  Ahat(%s): order %d, qN-degree %d, %d q-monomials in %d cells; annihilates all %d honest J windows (exact over Z): %s; %.0fs" % (
        a.knot, max(b for (b, _, _) in u), max(j for (_, j, _) in u), len(u), len({(b, j) for (b, j, _) in u}), nwin, ok, time.time() - t0), flush=True)
    os.makedirs('out/qholo', exist_ok=True)
    json.dump({'knot': a.knot, 'kind': 'A', 'order': int(order), 'coefficients': [[b, j, e, c] for (b, j, e), c in sorted(u.items())], 'valid': bool(ok), 'info': info, 'n_values': NJ, 'cells': cells}, open('out/qholo/%s_ahat.json' % a.knot, 'w'))
    from jdb import JDB; JDB().put_op(a.knot, 'A', u, valid=bool(ok), n_values=NJ, info=info, certificates={'annihilates_windows': nwin}, cells=len(cells), orientation=orient if not (a.order and a.qdeg) else 'box')
    print("  -> out/qholo/%s_ahat.json (valid: %s)" % (a.knot, ok))

def cmd_precompute(a):
    """Engine colours at points for several primes (one chunk per prime: the engine's chunk cost is overhead-bound, so
    one chunk of --points points costs about the same as one point).

    The primes run in separate processes only on the CPU backend.  A GPU backend must not be forked: each child opens
    its own Metal/CUDA context for a device that is already the bottleneck, so the processes contend rather than
    overlap, and on Metal they lose the shader compiler outright ("Unable to load kernel ... MTLCompilerService is no
    longer active") and abort.  A Pool whose worker aborts in C++ never returns, so that failure used to hang the
    parent instead of reporting; ProcessPoolExecutor raises BrokenProcessPool instead."""
    J, meta = load_J(a.knot); mmax = 3 * a.nmax + 4
    primes = PRIMES[:a.primes]
    chunk = a.chunk or a.points
    gpu = os.environ.get('MJ_BACKEND', 'numpy').lower() in ('mlx', 'cupy')
    if gpu or a.primes == 1:
        if gpu and a.primes > 1: print("  %s backend: %d primes run in this process (a GPU is not forkable)"
                                       % (os.environ.get('MJ_BACKEND'), a.primes), flush=True)
        for p in primes:
            ap = kauffman_points(p, a.points, mmax, seed=1)
            J_at_points(a.knot, J, meta, p, ap, a.nmax, 1, chunk=chunk); print("  p=%d done" % p, flush=True)
        return
    from concurrent.futures import ProcessPoolExecutor
    from multiprocessing import get_context
    with ProcessPoolExecutor(len(primes), mp_context=get_context('fork')) as ex:
        for p in ex.map(_precompute_one, [(a.knot, p, a.points, a.nmax, chunk) for p in primes]): print("  p=%d done" % p, flush=True)

def _precompute_one(args):
    knot, p, points, nmax = args[:4]; chunk = args[4] if len(args) > 4 else points
    J, meta = load_J(knot); mmax = 3 * nmax + 4
    ap = kauffman_points(p, points, mmax, seed=1); J_at_points(knot, J, meta, p, ap, nmax, 1, chunk=chunk); return p

def points_status(knot, primes):
    """(colours every stored point has, number of points) per prime, straight from the store."""
    from jdb import JDB
    db = JDB(); return {p: db.points_status(knot, p) for p in primes}

def main():
    ap = argparse.ArgumentParser(); sub = ap.add_subparsers(dest='cmd')
    pc = sub.add_parser('precompute'); pc.add_argument('knot'); pc.add_argument('--nmax', type=int, required=True); pc.add_argument('--points', type=int, default=180); pc.add_argument('--primes', type=int, default=3)
    pc.add_argument('--chunk', type=int, default=0, help='points held in memory at once (0: all of them); lower it when several primes run at once')
    c = sub.add_parser('recC'); c.add_argument('knot'); c.add_argument('--nmax', type=int, default=0); c.add_argument('--max-order', type=int, default=12)
    c.add_argument('--grow', action='store_true', help='compute more colours when the corner search runs out of them')
    c.add_argument('--max-colours', type=int, default=1200); c.add_argument('--points', type=int, default=2)
    c.add_argument('--ref-mode', default='measured', choices=['corner', 'measured', 'rational'])
    c.add_argument('--max-degree', type=int, default=0, help='0: as wide as the data allows'); c.add_argument('--primes', type=int, default=3); c.add_argument('--procs', type=int, default=8); c.add_argument('--band', type=int, default=64)
    h = sub.add_parser('ahat'); h.add_argument('knot'); h.add_argument('--order', type=int, default=0); h.add_argument('--qdeg', type=int, default=0)
    h.add_argument('--margin-extra', type=int, default=0); h.add_argument('--margin-auto', action='store_true'); h.add_argument('--orient', default='auto'); h.add_argument('--band', type=int, nargs=2, default=None)
    h.add_argument('--primes', type=int, default=3); h.add_argument('--procs', type=int, default=8)
    h.add_argument('--ref-mode', default='measured', choices=['corner', 'measured', 'rational'])
    a = ap.parse_args()
    if a.cmd == 'precompute': cmd_precompute(a)
    elif a.cmd == 'recC': cmd_recC(a)
    elif a.cmd == 'ahat': cmd_ahat(a)
    else: print(__doc__)

if __name__ == '__main__': main()
