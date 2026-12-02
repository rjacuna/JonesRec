"""Coloured Jones recurrences for knots, using Hologuess.

The solver knows nothing about knots: it takes a `Sequence` -- something it can evaluate at specialisations q -> g in
GF(p) -- and returns the minimal operator annihilating it.  What lives here is everything that IS about knots: where the
values come from (the skein engine at points, the honest values, the store), the two sequences worth solving, and the
certificates that only make sense for them.

  * s(k) = C(k), the Habiro coefficients, gives rec_C.  Its certificate is exact annihilation of every honest window
    over Z plus the Laurent-extension oracle: extending the honest C with the candidate must stay in Z[q, 1/q].
  * s(k) = J(k+1), the coloured Jones values, gives Ahat, with the meridian M = q^{colour-1} as in the Jones Recurrence
    database and in aj/pmbasis.py.  Its cells come from SkeinA's A-polynomial rather than from a corner search, so it
    drives the solver's stages directly instead of calling solve().

Colours are the cheap resource here: the skein engine evaluates J(N) at points directly with no interpolation, and
rec_C extends C(k), hence J(N), at a point to any colour in scalar arithmetic.

    sage -python aj/qholo.py precompute KNOT --nmax N [--points K] [--primes k] [--chunk C]
    sage -python aj/qholo.py recC KNOT [--nmax N] [--max-order R] [--max-degree D] [--primes k] [--procs P]
    sage -python aj/qholo.py ahat KNOT [--order r --qdeg d | cells from SkeinA] [--primes k] [--procs P]
    sage -python aj/qholo.py merge PATH             # fold a shard's store brought back from S3 into this one
"""
import sys, os, json, time, argparse, random
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ.setdefault(_v, '1')        # before numpy loads; see the note in skein/modjones.py
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'skein'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from hologuess import _qhsolve as qh
from knot_solver import KERNEL_BACKENDS, knot_solver, point_sampler
# Only what this module actually uses.  The previous list re-exported twenty-eight names to use five, which is how
# an unused helper with an int64 overflow in it kept looking live.  Anything else: reach for it through `qh.`.
from hologuess._qhsolve import (PRIMES, GUARD, NUSE_EXTRA, MEM_FRAC, pow_mod, inv_mod, eval_laurent, nullspace_mod, point_matrices,
                     annihilates_exactly, to_sage, probe_dim, extract, predict_band)


# ----------------------------------------------------------------------------------------------------------------------
# how much memory a batch may use
# ----------------------------------------------------------------------------------------------------------------------
def _ram_gb():
    try: return os.sysconf('SC_PAGE_SIZE') * os.sysconf('SC_PHYS_PAGES') / 2 ** 30
    except Exception:
        import subprocess
        try: return int(subprocess.run(['sysctl', '-n', 'hw.memsize'], capture_output=True, text=True).stdout) / 2 ** 30
        except Exception: return 0.0

def _rss_gb():
    """Resident size of this process AND everything it has forked, in GB.

    The workers hold the memory, not the parent, so a parent that measures only itself sees nothing and never shrinks
    its batches.  Current rather than peak, because the point is to watch a smaller batch take effect.

    Summing RSS across a fork tree counts shared copy-on-write pages once per process, so this OVER-reports, by the
    size of the parent's untouched pages times the worker count.  That is the safe direction for a guard whose job is
    to make batches smaller, and the alternative (Pss from smaps_rollup) is Linux-only and much slower to read."""
    import subprocess
    try:
        out = subprocess.run(['ps', '-eo', 'pid=,ppid=,rss='], capture_output=True, text=True).stdout
        kids = {}; rss = {}
        for line in out.splitlines():
            f = line.split()
            if len(f) != 3: continue
            try: pid, ppid, r = int(f[0]), int(f[1]), int(f[2])
            except ValueError: continue
            kids.setdefault(ppid, []).append(pid); rss[pid] = r
        tot = 0; stack = [os.getpid()]; seen = set()
        while stack:
            pid = stack.pop()
            if pid in seen: continue
            seen.add(pid); tot += rss.get(pid, 0); stack.extend(kids.get(pid, []))
        return tot * 1024 / 2 ** 30
    except Exception: return 0.0

# Peak working set of one engine worker, measured on 8_5 over colours 200..400 and chunks of 8, 16, 32 and 48
# points (one colour per fresh process, ru_maxrss):
#     peak GB  =  MEM_BASE + MEM_PER * colour^2 * points_in_chunk      (residuals under 0.13 GB)
# The n^2 is the fusion basis, which has about n labels on each side; the linear factor is the points sharing it,
# and it IS linear all the way to 48 points -- an earlier fit at 4 and 8 points had over-predicted large chunks by
# about 30%, not the several-fold that the workers' RESIDENT sizes suggested, because resident is not peak.  At
# colour 220 this puts sixteen 48-point workers at 24 GB, which is where a 24 GB machine began to swap.
MEM_BASE, MEM_PER = 0.284, 5.32e-07

def plan_chunk(nmax, budget, per, requested):
    """The largest batch that fits the budget, computed BEFORE anything runs.

    The reactive guard can only shrink a batch after one has finished, which is no help when the first batch is the
    one that does not fit -- and on a deep colour range the first batch is hours.  This sizes it from the measured
    model instead, and the guard stays as the backstop for whatever the model gets wrong."""
    if not budget or nmax <= 0: return requested
    fit = int((budget / max(1, per) - MEM_BASE) / (MEM_PER * nmax * nmax))
    if fit < 1:
        print("  memory budget %.1f GB over %d worker(s) does not fit one point at colour %d; using 1"
              % (budget, per, nmax), flush=True)
        return 1
    if fit >= requested: return requested
    print("  batch sized to %d points (not %d): %d worker(s) at colour %d need about %.2f GB each, budget %.1f GB"
          % (fit, requested, per, nmax, MEM_BASE + MEM_PER * nmax * nmax * fit, budget), flush=True)
    return fit

def mem_budget_gb(ways=1, share=MEM_FRAC):
    """What one engine process may hold before its batches are made smaller.

    The engine's working set is the fusion basis at the current colour times the points in the batch, so it grows with
    both, and the colour is not negotiable -- the batch is.  `ways` is how many of these processes run side by side
    (one per prime), and the share left over is what keeps the machine off swap: paging costs far more than the
    smaller batches do.  The share is the solver's MEM_FRAC (30%, JR_MEM_FRAC): the 55% this used to take, on top of
    what the rest of the machine holds, is what swapped the user out of their own computer during the 8_9 run.
    JR_MEM_BUDGET_GB overrides the whole calculation."""
    env = os.environ.get('JR_MEM_BUDGET_GB')
    if env:
        try: return float(env)
        except ValueError: pass
    ram = _ram_gb()
    return max(1.0, ram * share / max(1, ways)) if ram else 0.0


# ----------------------------------------------------------------------------------------------------------------------
# points (the primes themselves belong to the solver)
# ----------------------------------------------------------------------------------------------------------------------
def order_ok(qv, p, mmax):
    """Mask of q values with q^m != 1 for 1 <= m <= mmax, so no quantum integer, Habiro factor or twist vanishes up to
    that colour.  Used to re-validate stored points when the colour count grows."""
    x = qv.copy() % p; ok = np.ones(qv.shape[0], dtype=bool)
    for _ in range(mmax):
        ok &= x != 1; x = x * qv % p
    return ok

def knot_bridges(knot, meta=None):
    """The number of bridges b of the closure the skein engine evaluates for `knot` (modjones.closure_bridges of its
    route and strand count, from the store's knot_meta, else the values file, else the two-bridge table), or None when
    the knot has no presentation here."""
    import modjones as mj
    route = strands = None
    if meta is not None: strands, route = meta[1], meta[2]
    if not route:
        from jdb import JDB
        m = JDB().knot_meta(knot) or {}
        strands, route = m.get('strands'), m.get('route')
    if not route:
        for path in ('out/%s_cjones.json' % knot, 'out/ladder/%s_cjones.json' % knot):
            if os.path.exists(path):
                d = json.load(open(path)); strands, route = d.get('strands'), d.get('route'); break
    if not route or route not in ('markov', 'plat', 'plat2b'):
        return 2 if knot in mj.BRIDGE else None
    return mj.closure_bridges(route, int(strands or (4 if route == 'plat' else 3)))

def point_order(knot, nmax, meta=None):
    """The point filter for colours up to nmax: no q with q^m = 1 for m <= this order.  3*nmax + 4 is the store's
    historical filter; the skein engine needs no [k] = 0 up to modjones.generic_K(nmax, b) for a closure with b
    bridges ((b+1)(nmax-1)+2 exceeds 3*nmax+4 for b >= 4, where the plat engine would otherwise meet a zero quantum
    integer and raise), so the order is the larger of the two.  For b <= 3 it differs from 3*nmax+4 only through
    generic_K's 4n+2 term, from nmax = 7 on; a stored point is dropped only if its q has an order in between."""
    import modjones as mj
    b = knot_bridges(knot, meta)
    return max(3 * nmax + 4, mj.generic_K(nmax, b if b is not None else 3))

def points_for(knot, p, count, nmax, seed=1):
    """A point set of the requested size that reuses what the store already holds.  Growing the colour count tightens the
    condition a point must satisfy, so stored points are re-validated rather than regenerated: those that survive are
    kept (only a q of small multiplicative order is dropped) and the deterministic stream tops the rest up.  This is what
    makes growth cheap -- a kept point needs only the colours it is missing, never the ones already computed."""
    from jdb import JDB
    mmax = point_order(knot, nmax)
    a_st, J_st = JDB().points(knot, p)
    keep = []
    if a_st is not None and a_st.shape[0]:
        ok = order_ok(pow_mod(a_st % p, p - 1 - 4, p), p, mmax)
        # DEEPEST FIRST.  The store holds points at many depths, and extending a shallow one costs engine time
        # while a fully computed one costs nothing.  Taking them in stored order picked an arbitrary subset: for
        # 7_7 at 300 colours that was 149 short points chosen while 351 deep enough ones sat unused, and it gets
        # worse every run, because each run adds points only as deep as it needed.  That is engine work paid to
        # avoid reading data already on disk.
        depth = np.where((J_st < 0).any(axis=0), (J_st < 0).argmax(axis=0), J_st.shape[0]) if J_st is not None \
            else np.zeros(a_st.shape[0], dtype=np.int64)
        cand = [(int(d), int(a)) for a, o, d in zip(a_st, ok, depth) if o]
        cand.sort(key=lambda t: -t[0])
        keep = [a for _, a in cand]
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
# the Habiro transform, at points and exactly
# ----------------------------------------------------------------------------------------------------------------------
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
# knot data and the skein engine at points
# ----------------------------------------------------------------------------------------------------------------------
def load_J(knot):
    """Honest J values {e: c} (Laurent dicts) for N = 1..NJ from the store (or out/<knot>_cjones.json), and the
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

CHECKPOINT_COLOURS = int(os.environ.get('JR_CHECKPOINT_COLOURS', '25'))

def engine_points_task(args):
    """Pool task: J(N)|_q for N in (nmin, nmax] at a chunk of Kauffman points with the skein engine.

    The worker writes its own colour blocks to the store as it goes rather than only handing them back at the end.
    A deep colour range is many hours of work, and the parent cannot see inside it; a task killed at any point would
    otherwise return nothing at all.  The store is built for concurrent writers and insertion is idempotent, so the
    parent writing the same blocks again afterwards is harmless."""
    knot, word, m, route, p, apts, nmin, nmax = args[:8]; extra = args[8] if len(args) > 8 else {}
    import modjones as mj
    cb = None
    if knot and CHECKPOINT_COLOURS > 0:
        from jdb import JDB
        db = JDB()
        def cb(pts, nlo, vals):
            # A failed checkpoint must never take the run down with it, but it must not be invisible either: a gap
            # costs the colours above it until a later run refills them, and silence made that undiagnosable.
            try: db.put_blocks(knot, p, pts, nlo, vals, backend=mj.MJ_BACKEND)
            except Exception as e:
                print("  checkpoint at colours [%d, %d) failed, continuing: %s" % (nlo, nlo + vals.shape[0], e),
                      file=sys.stderr, flush=True)
    out = mj.jones_at_points(word, m, route, p, apts, nmax, nmin=nmin, on_block=cb,
                             block_colours=CHECKPOINT_COLOURS, **extra)
    return p, apts, out

def colour_slices(lo, hi, parts):
    """Colours (lo, hi] cut into at most `parts` contiguous ranges (a, b] of about equal cost.  Every colour is its own
    closure evaluation, costing about N^4 (modjones.jones_at_points), so the ranges shrink as the colours rise."""
    if parts <= 1 or hi - lo <= 1: return [(lo, hi)]
    w = np.cumsum(np.arange(lo + 1, hi + 1, dtype=np.float64) ** 4)
    cuts = sorted({lo, hi} | {lo + 1 + int(np.searchsorted(w, w[-1] * k / parts)) for k in range(1, parts)})
    return [(a, b) for a, b in zip(cuts[:-1], cuts[1:]) if a < b]

def J_at_points(knot, J, meta, p, apts, nmax, procs, cache_dir=None, verbose=True, chunk=48, mem_budget=None):
    """J(N)|_q for N = 1..nmax at the points q = a^-4: honest values evaluated exactly for N <= NJ, the skein engine for
    the rest.  Engine values live in the store per knot and prime as a matrix (colours x points) padded with -1
    where a point's colours have not been computed yet, so points with different colour counts coexist; cached points
    are reused, extended to more colours where needed (each colour is independent), never recomputed; new points are
    appended."""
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
        # ProcessPoolExecutor, not Pool: a Pool whose worker is killed (the OOM killer, a shutdown signal, a C-level
        # abort) never produces that job's result and never raises, so the parent waits for ever with no error.  This
        # is the hot path where that matters most, and it is exactly how a silent run looks from outside.
        if procs <= 1 or len(tasks) == 1: return [engine_points_task(t) for t in tasks]
        from concurrent.futures import ProcessPoolExecutor
        from multiprocessing import get_context
        with ProcessPoolExecutor(min(procs, len(tasks)), mp_context=get_context('fork')) as ex:
            return list(ex.map(engine_points_task, tasks))
    def run_sliced(grp, c, lo, hi):
        """J rows [lo, hi) at the points grp, in chunks of c points; returns (hi - lo) x len(grp).  When the chunks
        are fewer than the workers the colour range is cut as well, since every colour is independent: rec_C's
        detection grows TWO points, and uncut that was two busy workers out of sixteen for hours.  A slice's own
        checkpoints land only once the slices below it are stored (the store ignores a block above a gap); the
        parent stores the whole range when the batch returns."""
        pts = [grp[t:t + c] for t in range(0, len(grp), c)]
        cuts = colour_slices(lo, hi, max(1, procs // len(pts)))
        res = run([(knot, word, m, route, p, g, a, b, extra) for g in pts for a, b in cuts])
        vals = np.full((hi - lo, len(grp)), -1, dtype=np.int64)
        for i, (_, a_c, J_c) in enumerate(res):
            (a, b), s = cuts[i % len(cuts)], (i // len(cuts)) * c
            vals[a - lo:b - lo, s:s + len(a_c)] = J_c[a:b]
        return vals
    changed = False
    # Every batch is persisted as soon as it is computed, not at the end.  put_points stores, per point, only the
    # colours beyond what that point already holds, and ignores a block it already has, so writing often is cheap and
    # repeating a batch after a crash costs nothing.  A run that carries hundreds of points to hundreds of colours takes
    # many hours, and holding all of it in memory until the end means a crash at hour fifteen loses hour one.
    def persist():
        db.put_points(knot, p, ca, cJ, backend=mj.MJ_BACKEND)
    budget = mem_budget if mem_budget is not None else mem_budget_gb()
    # Sized BEFORE anything runs, from the measured model at the top colour (plan_chunk used to be wired into
    # precompute only, so a solver top-up ran 48-point chunks whatever depth it reached: sixteen of them at colour
    # 220 are 24 GB, which is where a 24 GB machine began to swap), and then capped by the work: a group of 124
    # points in 48-point chunks is three tasks, which left thirteen of sixteen workers idle for two hours.
    # Workers are capped by memory as well, not only batches: plan_chunk goes down to one point per worker and no
    # further, and at colour 1220 one point is about 1.07 GB -- sixteen workers are 17 GB.  Colour slices put every
    # worker near the top colour at once, so this bites harder since v1.7.1 (9_6's growth to 1220 ran sixteen).
    if budget:
        wmax = max(1, int(budget / (MEM_BASE + MEM_PER * nmax * nmax)))
        if wmax < procs:
            if verbose: print("  memory: %d worker(s) at colour %d, not %d (about %.2f GB each, budget %.1f GB)"
                              % (wmax, nmax, procs, MEM_BASE + MEM_PER * nmax * nmax, budget), flush=True)
            procs = wmax
    chunk = plan_chunk(nmax, budget, max(1, procs), chunk)
    def chunk_for(n_items): return max(1, min(chunk, -(-n_items // max(1, procs))))
    def shrink(chunk):
        """Batches are sized against measured memory, not a guess.  A batch that has just pushed this process past its
        budget is evidence the next one should be smaller; the run then slows a little instead of paging or dying, and
        because every batch is already persisted nothing is lost either way."""
        if not budget or chunk <= 4: return chunk
        rss = _rss_gb()
        if rss <= budget: return chunk
        new = max(4, chunk // 2)
        if verbose: print("  memory %.1f GB is past the %.1f GB budget: batches drop from %d points to %d"
                          % (rss, budget, chunk, new), flush=True)
        return new
    # cached points short of colours: extend from their own known count (grouped by that count)
    short = {}
    for i in range(K):
        a = int(apts[i])
        if a in have and valid[have[a]] < nmax: short.setdefault(int(valid[have[a]]), []).append(a)
    for n0, pts in short.items():
        pts = np.array(pts, dtype=np.int64); s0 = 0
        while s0 < len(pts):
            t0 = time.time(); c = chunk_for(len(pts) - s0); grp = pts[s0:s0 + c * max(1, procs)]
            cJ[n0:nmax, [have[int(a)] for a in grp]] = run_sliced(grp, c, n0, nmax)
            changed = True; persist(); s0 += len(grp)
            if verbose: print("  %s: skein engine J(%d..%d) at %d cached points (%d/%d), p=%d: %.0fs" % (
                knot, n0 + 1, nmax, len(grp), s0, len(pts), p, time.time() - t0), flush=True)
            chunk = shrink(chunk)
    missing = [i for i in range(K) if int(apts[i]) not in have]
    if missing:
        ma = apts[missing]; s0 = 0
        while s0 < len(ma):
            t0 = time.time(); c = chunk_for(len(ma) - s0); grp = ma[s0:s0 + c * max(1, procs)]
            # Lay down the honest colours for these fresh points first.  The workers checkpoint from colour NJ
            # upwards, and a block above a gap is ignored by the store, so the range below has to exist already.
            honest_blk = eval_laurent(J, pow_mod(grp, p - 1 - 4, p), p)[:NJ]
            db.put_blocks(knot, p, grp, 0, honest_blk, backend=mj.MJ_BACKEND)
            new_a = grp; new_J = np.full((rows, len(grp)), -1, dtype=np.int64)
            new_J[NJ:nmax] = run_sliced(grp, c, NJ, nmax); new_J[:NJ] = honest_blk
            ca = np.concatenate([ca, new_a]); cJ = np.concatenate([cJ, new_J], axis=1) if cJ.shape[1] else new_J
            have = {int(a): i for i, a in enumerate(ca)}; changed = True; persist(); s0 += len(grp)
            if verbose: print("  %s: skein engine J(%d..%d) at %d points (%d/%d), p=%d: %.0fs" % (
                knot, NJ + 1, nmax, len(grp), s0, len(ma), p, time.time() - t0), flush=True)
            chunk = shrink(chunk)
    if changed:
        persist()
        db.log(event='engine_points', knot=knot, prime=p, nmax=int(nmax), npoints=int(ca.shape[0]), backend=mj.MJ_BACKEND)
    for i in range(K): out[NJ:, i] = cJ[NJ:nmax, have[int(apts[i])]]
    if not (out[NJ:] >= 0).all():        # a real check, not an assert: -O would drop the only guard against a
        raise RuntimeError("%s p=%d: the store has a gap in the colours requested" % (knot, p))   # store gap
    return q, out

def points_status(knot, primes):
    """(colours every stored point has, number of points) per prime, straight from the store."""
    from jdb import JDB
    db = JDB(); return {p: db.points_status(knot, p) for p in primes}

def deepest_depth(knot, p, n=2):
    """Colours available at the n-th DEEPEST stored point.

    Detection uses two points and needs them deep: the degree horizon of the corner search is
    (colours - order - MARGIN)/(order + 1) - 1, so it is the depth of those two that decides whether a corner is
    reachable at all.  Sizing the sequence by points_status -- the depth EVERY point has -- throws that away.  8_5
    holds two points at 781 colours and the rest at 472; at 472 the horizon for order 18 is degree 22 and its
    corner at degree 36 cannot be seen, so the search returns nothing while the data to find it sits in the store."""
    from jdb import JDB
    import numpy as _np
    a, J = JDB().points(knot, p)
    if a is None or not a.shape[0]: return 0
    d = _np.sort(_np.where((J < 0).any(axis=0), (J < 0).argmax(axis=0), J.shape[0]))[::-1]
    return int(d[min(n, len(d)) - 1])


# ----------------------------------------------------------------------------------------------------------------------
# the two sequences worth solving
# ----------------------------------------------------------------------------------------------------------------------
class HabiroSequence(qh.Sequence):
    """C(k), the Habiro coefficients of a knot's coloured Jones values.  Terms are colours: the skein engine supplies
    J(N) at the points and the Habiro transform turns them into C(k), so growing the sequence means computing more
    colours -- the expensive resource, which is why detection grows only the two points it needs."""
    def __init__(self, knot, J, meta, procs, nmax, polys=None, chunk=48):
        self.knot, self.J, self.meta, self.procs, self.chunk = knot, J, meta, procs, chunk
        self._terms = nmax; self._polys = polys; self._cap = nmax

    def at(self, p, npts):
        n = self._cap
        ap = points_for(self.knot, p, max(npts, 2), n)
        q, Jq = J_at_points(self.knot, self.J, self.meta, p, ap, n, self.procs, chunk=self.chunk)
        return q, habiro_C_at(Jq, q, p)

    @property
    def terms(self): return self._terms

    def cap(self, n):
        """The extraction needs fewer colours than detection reached; never carry a point past what is needed."""
        self._cap = min(self._terms, max(n, 2))

    def grow(self, n):
        p = PRIMES[0]
        J_at_points(self.knot, self.J, self.meta, p, points_for(self.knot, p, 2, n)[:2], n, self.procs, verbose=False)
        self._terms = n; self._cap = n; return n

    @property
    def polys(self):
        if self._polys is None: self._polys = habiro_C_exact(self.J)
        return self._polys


class JonesSequence(qh.Sequence):
    """J(N), the coloured Jones values themselves, with the meridian acting as q^{N-1}.  Beyond the honest values the
    terms come from rec_C, which extends C(k) at a point in scalar arithmetic and rebuilds J from it."""
    def __init__(self, knot, J, meta, rec, procs, nmax, sampler=None):
        self.knot, self.J, self.meta, self.rec, self.procs = knot, J, meta, rec, procs
        self._terms = nmax; self._cap = nmax
        self.sampler = sampler

    def at(self, p, npts):
        n = self._cap
        ap = points_for(self.knot, p, max(npts, 2), n); q = pow_mod(ap, p - 1 - 4, p)
        def evaluate(points):
            Jq = eval_laurent(self.J, points, p)
            if n <= len(self.J): return Jq
            Cq = habiro_C_at(Jq, points, p)
            Cq = extend_C_at(Cq, self.rec, points, p, n)
            return J_from_C_at(Cq, points, p, n)
        if self.sampler is None:
            return q, evaluate(q)
        return q, self.sampler.evaluate(p, q, (max(len(self.J), n),), evaluate)

    @property
    def terms(self): return self._terms

    def cap(self, n): self._cap = min(self._terms, max(n, 2))

    @property
    def polys(self): return self.J


# ----------------------------------------------------------------------------------------------------------------------
# drivers
# ----------------------------------------------------------------------------------------------------------------------
def cmd_recC(a):
    with knot_solver(getattr(a, 'kernel_backend', None)) as (solver, backend):
        return _recC(a, solver, backend)


def _recC(a, solver, backend):
    J, meta = load_J(a.knot); NJ = len(J)
    # the DEEPEST two points, not the shallowest: detection only uses two, and their depth is what bounds the
    # degree horizon (see deepest_depth).  The extraction is sized separately, by restrict(), and capped down.
    stored = max(max([v[0] for v in points_status(a.knot, PRIMES[:1]).values()] or [0]),
                 deepest_depth(a.knot, PRIMES[0], 2))
    nmax = max(a.nmax, NJ, stored)          # start from the colours the store already holds, not from the honest count
    print("%s: %d honest J values%s" % (a.knot, NJ, '' if nmax == NJ else ', skein engine to N=%d' % nmax), flush=True)
    t0 = time.time(); C_exact = habiro_C_exact(J); print("  exact C(0..%d) in %.0fs" % (NJ - 1, time.time() - t0), flush=True)
    seq = HabiroSequence(a.knot, J, meta, a.procs, nmax, C_exact, chunk=a.chunk or 48)
    from jdb import JDB
    u, info = solver.solve(seq, PRIMES[:a.primes], a.procs, a.max_order, a.max_degree,
                       band=None if not a.band else (-a.band, a.band), ref_mode=a.ref_mode,
                       grow_to=(a.max_colours if a.grow else 0), label='rec_C(%s)' % a.knot, min_primes=a.min_primes, max_points=a.max_points,
                       store=JDB().kernel_store())   # permanent: an interrupted extraction resumes, see Hologuess's kernel store
    if u is None:
        print("  no rec_C with a one-dimensional kernel within order <= %d%s; orders proved empty %s" % (
            a.max_order, '' if a.max_degree <= 0 else ', degree <= %d' % a.max_degree, info['proved_empty']))
        multi, gaps = info['higher_dimensional'], info['gaps']
        if multi:
            need = min((g[2] for g in gaps if isinstance(g[2], int)), default=0)
            print("  boxes with a higher-dimensional kernel: %s; the minimal operator sits at a lower order and a degree"
                  " the data cannot reach yet (%d colours would test the next one)" % (multi, need))
        elif gaps: print("  data gaps %s" % gaps[:6])
        return
    r, d = info['corner']
    info['kernel_backend'] = backend
    ok, nwin = solver.annihilates_exactly(u, C_exact); lau = ok and laurent_extension_ok(u, C_exact)
    print("  rec_C(%s): order %d, qk-degree %d, %d q-monomials; annihilates all %d honest C windows: %s; Laurent extension: %s; %.0fs" % (
        a.knot, r, d, len(u), nwin, ok, lau, time.time() - t0), flush=True)
    os.makedirs('out/qholo', exist_ok=True)
    json.dump({'knot': a.knot, 'kind': 'C', 'order': r, 'degree': d, 'cells': [[b, j, e, c] for (b, j, e), c in sorted(u.items())],
               'valid': bool(ok and lau), 'info': info, 'n_values': NJ}, open('out/qholo/%s_recC.json' % a.knot, 'w'))
    from jdb import JDB; JDB().put_op(a.knot, 'C', u, valid=bool(ok and lau), n_values=NJ, info=info,
                                      certificates={'annihilates_windows': nwin, 'laurent_extension': bool(lau)})
    print("  -> out/qholo/%s_recC.json (valid: %s)" % (a.knot, ok and lau))
    show_op(u, 'C', a.knot)

def load_recC(knot):
    from opstore import OpStore
    coefficients, revision = OpStore().best(knot, 'C')
    if coefficients and revision['valid']:
        rows = ((b, j, e, c) for (b, j, e), c in coefficients.items())
        order = revision['ord']
    else:
        path = 'out/qholo/%s_recC.json' % knot
        if not os.path.exists(path):
            return None
        with open(path) as source:
            rec = json.load(source)
        if not rec['valid']:
            return None
        rows, order = rec['cells'], rec['order']
    cells = {}
    for b, j, e, c in rows:
        cells.setdefault((b, j), {})[e] = c
    return order, cells

def cmd_ahat(a):
    with knot_solver(getattr(a, 'kernel_backend', None)) as (solver, backend):
        return _ahat(a, solver, backend)


def _verified_margin(dim_at, lo, tested, dimension):
    if dimension:
        candidate = max(lo, tested - dimension + 1)
        if dim_at(candidate) == 1 and (candidate == lo or dim_at(candidate - 1) == 0):
            return candidate
    return None


def _ahat(a, solver, backend):
    J, meta = load_J(a.knot); NJ = len(J)
    orient = 'box'
    if a.order and a.qdeg: cells = [(b, j) for b in range(a.order + 1) for j in range(a.qdeg + 1)]; order = a.order
    else:
        from knotcells import apoly, cells_for, jones_orientation, L, M
        Ared = apoly(a.knot); order = Ared.degree(L) + 1; dM2 = Ared.degree(M) // 2 + a.margin_extra
        jf = 'out/%s_cjones.json' % a.knot if os.path.exists('out/%s_cjones.json' % a.knot) else 'out/ladder/%s_cjones.json' % a.knot
        orient = a.orient if a.orient != 'auto' else (jones_orientation(a.knot, jf) or 'plain')
        cells, _, _ = cells_for(Ared, dM2, orient == 'mirror')
        print("%s: SkeinA cells: order %d, margin %d, %d cells, orientation %s" % (a.knot, order, dM2, len(cells), orient), flush=True)
    rec = load_recC(a.knot)
    t0 = time.time()
    def make_seq(cells, sampler=None):
        nrows = len(cells) + NUSE_EXTRA; nmax = nrows + order + 2
        if nmax > NJ and rec is None: raise ValueError("%d colours needed at the points, %d honest values and no certified rec_C" % (nmax, NJ))
        return JonesSequence(a.knot, J, meta, rec, a.procs, nmax, sampler), nrows, nmax
    if a.margin_auto and not (a.order and a.qdeg):
        # The classical degree estimates the content margin. Seek the smallest box whose modular kernel is a line.
        # Too small a box has no kernel; too large a
        # box holds a module -- every q^N-multiple of the operator fits, so the dimension grows with the margin (9_1 is
        # already at dimension 7 with the estimated margin) -- and any element picked out of it is non-minimal.
        # A probe is one nullspace at one point, seconds each.  At margin m the kernel holds (q^N)^i * Ahat for
        # every i <= m - m0, so its dimension is m - m0 + 1 and the first non-empty probe names the minimal margin
        # m0 outright.  The guess is verified (dimension 1 at m0, none at m0 - 1); if the picture is not that plain
        # the margins under the probe are walked one by one.  8_8 needs margin 94 over an estimate of 30, past the
        # cap of estimate + 60 that used to end the scan with an error.
        #
        # The SHAPE is a bound too.  The box is the Newton polygon of (L-1) * A_K with A_K squarefree (CCGLS), and
        # that is the order deg_L A_K + 1 the AJ conjecture predicts -- but eps(Ahat) may carry a factor of A_K more
        # than once. The stored 8_11 = b(27, 10) candidate has M^6 L + 1 twice in its specialization,
        # has order 13, and no tested margin of the squarefree polygon holds it (dimension 0 up to
        # 433). This is search evidence, not an epimorphism or minimality proof; see PLAN.md.
        # So when a shape holds nothing, the multiplicities are raised one factor at a time, least added
        # L-degree first, and the margin is scanned in the first shape that holds an operator.  A shape is judged by
        # first checking the classical margin estimate. If it misses, an empty kernel at the cap rules out
        # every smaller margin in this shape, since the boxes are nested.
        facs = sorted([f for f, _ in Ared.factor()], key=lambda f: (f.degree(L), f.degree(M)))
        def shapes():
            yield (), Ared
            from itertools import combinations_with_replacement
            for k in (1, 2):
                for extra in sorted(combinations_with_replacement(range(len(facs)), k),
                                    key=lambda ix: (sum(facs[i].degree(L) for i in ix), sum(facs[i].degree(M) for i in ix))):
                    P = Ared
                    for i in extra: P *= facs[i]
                    yield extra, P
        chosen = None
        for extra, P in shapes():
            seen = {}; dP = P.degree(M) // 2 + a.margin_extra; order = P.degree(L) + 1
            def dim_at(m, P=P, seen=seen):
                if m not in seen:
                    cells, _, _ = cells_for(P, m, orient == 'mirror'); seq, nrows, nmax = make_seq(cells)
                    seen[m] = solver.probe_dim(seq.at, cells, PRIMES[0], nrows)
                    print("  margin %d: %d cells, kernel dimension %d at a point" % (m, len(cells), seen[m]), flush=True)
                return seen[m]
            lo, step, hi = max(0, a.margin_extra), 8, dP + 400
            if extra:
                print("%s: raising the multiplicity of %s: order %d" % (a.knot, ' * '.join('(%s)' % facs[i] for i in extra), order), flush=True)
            estimate = max(lo, dP)
            chosen = _verified_margin(dim_at, lo, estimate, dim_at(estimate))
            if chosen is not None:
                Ared = P
                break
            dcap = dim_at(hi)
            if dcap == 0:
                print("  no operator in this shape at any margin up to %d" % hi, flush=True); continue
            # the cap probe names the minimal margin as the first probe of the walk would: hi - dim + 1, verified
            chosen = _verified_margin(dim_at, lo, hi, dcap)
            if chosen is not None:
                Ared = P; break
            for m in range(lo, hi + 1, step):
                d = dim_at(m)
                if d == 0: continue
                chosen = _verified_margin(dim_at, lo, m, d)
                if chosen is None:
                    for mm in range(max(lo, m - step + 1), m + 1):
                        dd = dim_at(mm)
                        if dd == 1: chosen = mm
                        if dd: break
                break
            if chosen is None: raise RuntimeError("the shape %s holds an operator but no margin up to %d gives a one-dimensional kernel; probes: %s" % (extra, hi, sorted(seen.items())))
            Ared = P
            break
        if chosen is None: raise RuntimeError("no shape up to two extra factors of A_K gives an operator (factors %s)" % [str(f) for f in facs])
        dM2 = chosen; cells, _, _ = cells_for(Ared, dM2, orient == 'mirror')
    seq, nrows, nmax = make_seq(cells, point_sampler())
    if nmax > NJ: print("  %d honest J values; colours to %d from rec_C(%s) (order %d) at the points" % (NJ, nmax, a.knot, rec[0]), flush=True)
    band = tuple(a.band) if a.band else None          # None: predicted from the degrees of J, then sharpened on the reference cell
    if band is None: solver.plan(seq, cells, nrows)
    # points cost nullspaces here, not engine colours (rec_C extends J at a point in scalar arithmetic), so a wide
    # band is cheaper than a round per reference candidate
    from jdb import JDB
    u, info = solver.extract(seq.at, cells, PRIMES[:a.primes], band, a.procs, label='Ahat(%s)' % a.knot,
                      nrows=nrows, ref_mode=a.ref_mode, polys=seq.polys, min_primes=a.min_primes, max_points=a.max_points,
                      store=JDB().kernel_store())
    info['kernel_backend'] = backend
    ok, nwin = solver.annihilates_exactly(u, J)
    print("  Ahat(%s): order %d, qN-degree %d, %d q-monomials in %d cells; annihilates all %d honest J windows (exact over Z): %s; %.0fs" % (
        a.knot, max(b for (b, _, _) in u), max(j for (_, j, _) in u), len(u), len({(b, j) for (b, j, _) in u}), nwin, ok, time.time() - t0), flush=True)
    os.makedirs('out/qholo', exist_ok=True)
    json.dump({'knot': a.knot, 'kind': 'A', 'order': int(order), 'coefficients': [[b, j, e, c] for (b, j, e), c in sorted(u.items())],
               'valid': bool(ok), 'info': info, 'n_values': NJ, 'cells': cells}, open('out/qholo/%s_ahat.json' % a.knot, 'w'))
    from jdb import JDB; JDB().put_op(a.knot, 'A', u, valid=bool(ok), n_values=NJ, info=info,
                                      certificates={'annihilates_windows': nwin}, cells=len(cells), orientation=orient,
                                      shape=str(Ared.factor()) if orient != 'box' else 'box')
    print("  -> out/qholo/%s_ahat.json (valid: %s)" % (a.knot, ok))
    show_op(u, 'A', a.knot)

def show_op(u, kind, knot, max_core=60):
    """The operator in Garoufalidis' E, Q notation (aj/pretty.py) for the log: every coefficient's binomial factors
    in full, cores longer than max_core terms abbreviated to their size.  A display only: it can never fail a run."""
    try:
        from pretty import pretty, action_legend
        print(action_legend(kind), flush=True)
        print(pretty(u, kind, 'EQ', knot, max_core=max_core, factor='binomial'), flush=True)
        print("  (full form: sage -python aj/pretty.py %s --kind %s [--style ascii|latex] [--q1 --ML])" % (knot, kind), flush=True)
    except Exception as e: print("  (pretty form unavailable: %s: %s)" % (type(e).__name__, e), flush=True)

def cmd_precompute(a):
    """Engine colours at points for several primes.

    The primes run in separate processes only on the CPU backend.  A GPU backend must not be forked: each child opens
    its own Metal/CUDA context for a device that is already the bottleneck, so the processes contend rather than
    overlap, and on Metal they lose the shader compiler outright ("Unable to load kernel ... MTLCompilerService is no
    longer active") and abort.  A Pool whose worker aborts in C++ never returns, so that failure used to hang the
    parent instead of reporting; ProcessPoolExecutor raises BrokenProcessPool instead."""
    J, meta = load_J(a.knot); mmax = point_order(a.knot, a.nmax, meta)
    # points_for, not kauffman_points: it re-validates and REUSES what the store already holds, deepest first, and
    # only tops up from the deterministic stream.  kauffman_points regenerates from scratch against mmax = point_order(knot, nmax),
    # so a run at a different --nmax could pick a different set and recompute points already on disk.
    primes = PRIMES[:a.primes]
    chunk = a.chunk or a.points
    # The point stream is deterministic in (prime, seed, NMAX) -- not just (prime, seed), because kauffman_points
    # rejects a point whose q has order below point_order(knot, nmax), so a larger nmax yields a different stream.  Shards must
    # therefore agree on --nmax as well as --points, or they compute different point sets and merge into a union
    # that covers neither.  Given that, shard i of k takes every k-th point with no coordinator and no shared
    # state: the slices are disjoint and cover the set, and each point's colours are an immutable block, so the
    # results merge by union in any order.
    shard = None
    if a.shard:
        i, k = (int(x) for x in a.shard.split('/'))
        if not (0 <= i < k): raise SystemExit("--shard i/k needs 0 <= i < k")
        shard = (i, k)
        print("  shard %d of %d: every shard of this run MUST use the same --nmax (%d) and --points (%d), or the "
              "point streams differ" % (i, k, a.nmax, a.points), flush=True)
    gpu = os.environ.get('MJ_BACKEND', 'numpy').lower() in ('mlx', 'cupy')
    # Points are independent, so the work is parallel to whatever width the machine has: one process per prime, and
    # within each of those a pool over the batches.  Sizing it by the prime count alone leaves a large machine idle --
    # three cores of it, however many it has.
    cores = a.procs or (os.cpu_count() or 4)
    per = 1 if gpu else max(1, cores // max(1, len(primes)))
    ways = 1 if (gpu or a.primes == 1) else len(primes)
    budget = mem_budget_gb(ways=ways)
    if not a.chunk:
        chunk = plan_chunk(a.nmax, budget, per, chunk)
    
    print("  %.0f GB of memory, %d core(s): %d engine process(es) x %d worker(s), batch budget %.1f GB, %d points per batch%s"
          % (_ram_gb(), cores, ways, per, budget, chunk,
             '' if shard is None else "; shard %d of %d" % (shard[0], shard[1])), flush=True)
    if gpu or a.primes == 1:
        if gpu and a.primes > 1: print("  %s backend: %d primes run in this process (a GPU is not forkable)"
                                       % (os.environ.get('MJ_BACKEND'), a.primes), flush=True)
        for p in primes:
            ap = shard_points(points_for(a.knot, p, a.points, a.nmax), shard)   # reuse stored points
            J_at_points(a.knot, J, meta, p, ap, a.nmax, per, chunk=chunk, mem_budget=budget); print("  p=%d done" % p, flush=True)
        return
    from concurrent.futures import ProcessPoolExecutor
    from multiprocessing import get_context
    with ProcessPoolExecutor(len(primes), mp_context=get_context('fork')) as ex:
        for p in ex.map(_precompute_one, [(a.knot, p, a.points, a.nmax, chunk, budget, per, shard) for p in primes]): print("  p=%d done" % p, flush=True)

def cmd_merge(a):
    """Fold another store's engine blocks and honest values into this one: a shard's state_TAG.sqlite brought back
    from S3, or any store built elsewhere.  Blocks are immutable and keyed by (knot, prime, point, colour range), so
    the union is INSERT OR IGNORE and nothing local is changed or removed; run it once per shard, in any order."""
    from jdb import JDB
    db = JDB()
    with db._con() as con:
        con.execute("ATTACH DATABASE ? AS remote", (a.path,))
        con.execute("BEGIN IMMEDIATE")
        nb = con.execute("INSERT OR IGNORE INTO jblocks (knot, prime, apt, nlo, nhi, data, backend, created)"
                         " SELECT knot, prime, apt, nlo, nhi, data, backend, created FROM remote.jblocks").rowcount
        nh = con.execute("INSERT OR IGNORE INTO honest (knot, n, value, terms, source, created)"
                         " SELECT knot, n, value, terms, source, created FROM remote.honest").rowcount
    db.log(event='merge', path=a.path, blocks=int(nb), honest=int(nh))
    print("  merged %d new blocks and %d new honest values from %s" % (nb, nh, a.path))

def shard_points(ap, shard):
    """This machine's slice of a deterministic point set: every k-th point starting at i."""
    return ap if shard is None else ap[shard[0]::shard[1]]

def _precompute_one(args):
    knot, p, points, nmax = args[:4]; chunk = args[4] if len(args) > 4 else points
    budget = args[5] if len(args) > 5 else None; per = args[6] if len(args) > 6 else 1
    shard = args[7] if len(args) > 7 else None
    J, meta = load_J(knot); mmax = point_order(knot, nmax, meta)
    ap = shard_points(points_for(knot, p, points, nmax), shard)                 # reuse stored points
    J_at_points(knot, J, meta, p, ap, nmax, per, chunk=chunk, mem_budget=budget); return p


def main():
    ap = argparse.ArgumentParser(); sub = ap.add_subparsers(dest='cmd')
    pc = sub.add_parser('precompute'); pc.add_argument('knot'); pc.add_argument('--nmax', type=int, required=True); pc.add_argument('--points', type=int, default=180); pc.add_argument('--primes', type=int, default=3)
    pc.add_argument('--chunk', type=int, default=0, help='points held in memory at once (0: all of them); lower it when several primes run at once')
    pc.add_argument('--procs', type=int, default=0, help='total worker processes, shared out across the primes (0: one per core)')
    pc.add_argument('--shard', default='', help='i/k: compute only every k-th point starting at i, for splitting one point set across machines')
    c = sub.add_parser('recC'); c.add_argument('knot'); c.add_argument('--nmax', type=int, default=0); c.add_argument('--max-order', type=int, default=12)
    c.add_argument('--grow', action='store_true', help='compute more colours when the corner search runs out of them')
    c.add_argument('--max-colours', type=int, default=1200); c.add_argument('--points', type=int, default=2)
    c.add_argument('--ref-mode', default='measured', choices=['corner', 'measured', 'rational'])
    c.add_argument('--max-degree', type=int, default=0, help='0: as wide as the data allows'); c.add_argument('--primes', type=int, default=3); c.add_argument('--procs', type=int, default=8)
    c.add_argument('--band', type=int, default=0, help='0: predict the band from the degrees of the sequence')
    c.add_argument('--chunk', type=int, default=0, help='points per engine task in a top-up (0: 48, then sized to memory and to the work)')
    c.add_argument('--min-primes', type=int, default=qh.MIN_PRIMES, help='primes whose reconstructions must agree before the extraction stops adding primes')
    c.add_argument('--max-points', type=int, default=8000, help='widest band tried with one reference cell before switching to the next.  The old cap of 2400 failed 8_9 after '
                   'two hours: every reference has a denominator of degree about 1208, so every one needs 2600-odd points, and cycling references only repeats the measurement')
    h = sub.add_parser('ahat'); h.add_argument('knot'); h.add_argument('--order', type=int, default=0); h.add_argument('--qdeg', type=int, default=0)
    h.add_argument('--margin-extra', type=int, default=0); h.add_argument('--margin-auto', action='store_true'); h.add_argument('--orient', default='auto'); h.add_argument('--band', type=int, nargs=2, default=None)
    h.add_argument('--primes', type=int, default=3); h.add_argument('--procs', type=int, default=8)
    h.add_argument('--ref-mode', default='measured', choices=['corner', 'measured', 'rational'])
    h.add_argument('--min-primes', type=int, default=qh.MIN_PRIMES, help='primes whose reconstructions must agree before the extraction stops adding primes')
    h.add_argument('--max-points', type=int, default=8000, help='widest band tried with one reference cell before switching to the next (points cost nullspaces only here)')
    mg = sub.add_parser('merge', help='fold another store (a shard brought back from S3) into this one'); mg.add_argument('path')
    for parser in (h, c):
        parser.add_argument('--kernel-backend', choices=KERNEL_BACKENDS,
                            help='default: JONESREC_KERNEL_BACKEND or auto (prefer Hologuess FLINT)')
    a = ap.parse_args()
    if a.cmd == 'merge': cmd_merge(a)
    elif a.cmd == 'precompute': cmd_precompute(a)
    elif a.cmd == 'recC': cmd_recC(a)
    elif a.cmd == 'ahat': cmd_ahat(a)
    else: print(__doc__)

if __name__ == '__main__': main()
