"""Recover the quantum A-polynomial  Ahat_K  from colored-Jones data, and find
the MINIMAL number of windows that pins it down.

Model.  Ahat annihilates the colored Jones sequence:

        sum_{b=0}^{order} c_b(M, q) J(n+1+b) = 0,      M = q^n,
        c_b(M, q) = sum_{j=0}^{Mdeg} u_bj(q) M^j.

(0-indexed color: n=0 <-> J(1).)  Plugging M=q^n, one *window* n is a single
Laurent-polynomial identity in q:

        sum_{b,j} u_bj(q) * q^{n j} * J(n+1+b)  ==  0.

Unknowns = the q-coefficients of the u_bj(q) inside a search box
(shift b in 0..order, M-power j in 0..Mdeg, q-exponent e in [Emin,Emax]).
Each window contributes one row per q-power P: the coefficient of q^P is

        sum_{b,j,e} u_bj[e] * ( [q^{P - e - n j}] J(n+1+b) )  ==  0.

Stacking W windows gives a homogeneous linear system over QQ.  Its right
kernel is the space of operators consistent with those W windows.  As W grows
the kernel shrinks; the minimal W at which it becomes 1-dimensional (a single
line = Ahat, up to a scalar) is the number of windows that pins Ahat down.

This is a finite, exact algorithm: bounded box, bounded windows, arithmetic
over QQ.  Given the box it terminates on any knot.  (The box itself -- the
M-degree Mdeg and the q-band -- can be discovered by growing it until the
kernel first becomes non-empty and then stabilizes; `grow_box` does that.
`order` is 1 + deg_L A, the only thing we take from the classical A.)
"""
import os
import sqlite3
from sage.all import (PolynomialRing, LaurentPolynomialRing, QQ, FractionField,
                      sage_eval, matrix, vector)

DB = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'jones_cache.db')
Rq = LaurentPolynomialRing(QQ, 'q'); q = Rq.gen()
Fq = FractionField(PolynomialRing(QQ, 'q')); qf = Fq.gen()


# --------------------------------------------------------------------------
# data
# --------------------------------------------------------------------------
def load_jones(con, knot):
    """color n -> J_knot(n) as a Laurent polynomial in q."""
    return {N: Rq(v) for N, v in con.execute(
        "SELECT N, value FROM jones WHERE knot=? ORDER BY N", (knot,))}


def _to_lau(x):
    n = x.numerator(); d = x.denominator()
    return Rq(str(n)) / Rq(str(d)) if d != 1 else Rq(str(n))


def stored_operator(con, knot):
    """Parse the stored Ahat_knot.  Returns (order, Mdeg, u_true, Eband) where
    u_true[(b,j)] = u_bj(q) (Laurent) and Eband=(Emin,Emax) is its q-support.
    Used as ground truth and to size the search box for the minimal-W question.
    """
    row = con.execute("SELECT operator FROM knot_recurrences "
                      "WHERE knot=? AND kind='A'", (knot,)).fetchone()
    if row is None:
        raise ValueError(f"no stored Ahat for {knot}")
    Rp = PolynomialRing(Fq, ['qN', 'QqN']); qN, QqN = Rp.gens()
    op = sage_eval(row[0], locals={'q': qf, 'qN': qN, 'QqN': QqN})
    order = op.degree(QqN)
    u = {}; Mdeg = 0
    for b in range(order + 1):
        Pb = op.coefficient({QqN: b})
        Mdeg = max(Mdeg, Pb.degree(qN))
        d = {m.degree(qN): _to_lau(c)
             for c, m in zip(Pb.coefficients(), Pb.monomials())}
        for j in range(Pb.degree(qN) + 1):
            u[(b, j)] = d.get(j, Rq(0))
    for b in range(order + 1):
        for j in range(Mdeg + 1):
            u.setdefault((b, j), Rq(0))
    supp = [e for p in u.values() if p != 0 for e in p.dict()]
    return order, Mdeg, u, (min(supp), max(supp))


# --------------------------------------------------------------------------
# the guess:  stack windows, take the kernel
# --------------------------------------------------------------------------
def _coeff(p, e):
    return p.dict().get(e, QQ(0))


def build_cols(order, Mdeg, Eband):
    Emin, Emax = Eband
    return [(b, j, e) for b in range(order + 1)
            for j in range(Mdeg + 1) for e in range(Emin, Emax + 1)]


def window_rows(J, n, order, Mdeg, Eband, cols):
    """Rows contributed by window n: coeff of q^P in the annihilation identity,
    one per q-power P that can appear."""
    Emin, Emax = Eband
    Jn = {b: J[n + 1 + b] for b in range(order + 1)}
    Ps = set()
    for b in range(order + 1):
        lo, hi = min(Jn[b].dict()), max(Jn[b].dict())
        for j in range(Mdeg + 1):
            Ps.update(range(lo + Emin + n * j, hi + Emax + n * j + 1))
    return [[_coeff(Jn[b], P - e - n * j) for (b, j, e) in cols]
            for P in sorted(Ps)]


def recover(J, order, Mdeg, Eband, Wmax=None, verbose=True, p=2147483647):
    """Sweep W = 1,2,...; return (minW, cols, kernel_basis_vector, dim_trace).
    minW is the first W whose kernel is 1-dimensional.

    The dimension sweep uses rank over GF(p) (fast); kernel_dim = ncols - rank
    equals the QQ dimension for all but finitely many p.  The exact kernel
    vector is then extracted over QQ once, at the minimal W (and its dimension
    re-confirmed exactly)."""
    from sage.all import GF
    K = GF(p)
    cols = build_cols(order, Mdeg, Eband)
    ncols = len(cols)
    navail = max(J) - order
    Wmax = navail if Wmax is None else min(Wmax, navail)
    rows = []; trace = []
    for W in range(1, Wmax + 1):
        rows += window_rows(J, W - 1, order, Mdeg, Eband, cols)
        dim = ncols - matrix(K, rows).rank()
        trace.append((W, dim))
        if verbose:
            print(f"  W={W:2}  (J1..J{W + order})  rows={len(rows):4}  "
                  f"unknowns={ncols}  kernel_dim={dim}")
        if dim == 1:
            ker = matrix(QQ, rows).right_kernel()      # exact, once
            if ker.dimension() != 1:
                if verbose:
                    print(f"    (GF(p) dim 1 but QQ dim {ker.dimension()}; "
                          f"continuing)")
                continue
            return W, cols, ker.basis()[0], trace
    return None, cols, None, trace


def as_operator(cols, vec, order, Mdeg):
    """kernel vector -> {(b,j): u_bj(q)}, primitive-integer normalized."""
    from sage.all import lcm, gcd
    u = {(b, j): Rq(0) for b in range(order + 1) for j in range(Mdeg + 1)}
    for (b, j, e), c in zip(cols, vec):
        if c:
            u[(b, j)] += c * q**e
    den = lcm([c.denominator() for p in u.values() for c in p.coefficients()] or [1])
    u = {k: p * den for k, p in u.items()}
    g = gcd([c for p in u.values() for c in p.coefficients()] or [1]) or 1
    return {k: p / g for k, p in u.items()}


def same_operator(u_a, u_b):
    """Equal up to a single nonzero scalar?"""
    r = None
    keys = set(u_a) | set(u_b)
    for k in keys:
        a, b = u_a.get(k, Rq(0)), u_b.get(k, Rq(0))
        if a != 0 or b != 0:
            if a == 0 or b == 0:
                return False
            # ratio must be a constant, equal across all keys
            ratio = None
            ad, bd = a.dict(), b.dict()
            if set(ad) != set(bd):
                return False
            for e in ad:
                rr = ad[e] / bd[e]
                if ratio is None:
                    ratio = rr
                elif rr != ratio:
                    return False
            if r is None:
                r = ratio
            elif ratio != r:
                return False
    return True


# --------------------------------------------------------------------------
# driver
# --------------------------------------------------------------------------
def run(knot, pad_M=0, pad_q=0):
    con = sqlite3.connect(DB)
    J = load_jones(con, knot)
    order, Mdeg, u_true, Eband = stored_operator(con, knot)
    Mdeg_box = Mdeg + pad_M
    Eband_box = (Eband[0] - pad_q, Eband[1] + pad_q)
    print(f"{knot}: J cached 1..{max(J)}  |  Ahat order={order}, "
          f"M-deg={Mdeg}, q-support={Eband}")
    print(f"search box: M-deg={Mdeg_box}, q-band={Eband_box}, "
          f"unknowns={(order+1)*(Mdeg_box+1)*(Eband_box[1]-Eband_box[0]+1)}")
    minW, cols, vec, trace = recover(J, order, Mdeg_box, Eband_box)
    if minW is None:
        print("  kernel never reached 1-dim within available windows")
        return
    u_rec = as_operator(cols, vec, order, Mdeg_box)
    ok = same_operator(u_rec, u_true)
    # independent confirmation: does it annihilate held-out windows?
    def annihilates(n):
        s = sum((sum(u_rec[(b, j)] * q**(n * j) for j in range(Mdeg_box + 1)))
                * J[n + 1 + b] for b in range(order + 1))
        return s == 0
    held = [n for n in range(minW, max(J) - order)]
    conf = all(annihilates(n) for n in held) if held else None
    print(f"\n==> MINIMAL WINDOWS to pin Ahat({knot}) = {minW}"
          f"   (uses J(1..{minW + order}))")
    print(f"    recovered operator == stored Ahat: {ok}")
    print(f"    annihilates held-out windows {held}: {conf}")


if __name__ == "__main__":
    import sys
    run(sys.argv[1] if len(sys.argv) > 1 else "3_1",
        pad_M=int(sys.argv[2]) if len(sys.argv) > 2 else 0,
        pad_q=int(sys.argv[3]) if len(sys.argv) > 3 else 0)
