"""A runtime patch of ore_algebra 0.5: q-recurrence `right_factors(order=1)` misses q-hypergeometric right factors.

WHAT IS WRONG (ore_algebra 0.5, the only version this patch applies to).  For an operator L = sum_b p_b(x) Q^b with
Q: x -> q x, `right_factors(order=1)` (ore_operator_1_1.py, UnivariateOreOperatorOverUnivariateRing) finds the
q-hypergeometric solutions from local data at the finite singular q-orbits and at the special points x = 0, oo, the
latter from `_local_data_at_special_points` (q_operator_1_1.py).  Faults, all at 0 and oo or in the bookkeeping:

  1. The characteristic roots phi of a Newton-polygon edge of slope gamma are read from the UNTWISTED edge polynomial
     sum_b c_b T^(b - b0).  For a solution with y(qx)/y(x) ~ phi x^gamma one has
         y(q^b x)/y(x) ~ phi^b q^(gamma C(b,2)) x^(gamma b),
     so the edge equation is  sum_b c_b q^(gamma C(b,2)) phi^b = 0  (absolute b).  When gamma != 0 the untwisted roots
     are wrong: an edge of length >= 2 can have irrational untwisted roots while the true ones are rational (they are
     then dropped as "needing an algebraic extension"), and a length-1 edge not starting at b = 0 gets phi off by
     q^(gamma b0).  (0.5's code at oo carries a hand correction marked `# is this right?`.)
  2. `right_factors` merges the local types at oo on (phi, alpha) only, ignoring gamma, so two types with the same phi
     and different x-powers lose one gamma.
  3. The search prunes by dimension: after a find it subtracts the NUMBER of solutions found from the dimension left
     at each finite local type used and at the type at oo.  Local data at 0 whose phi's differ by powers of q (the
     types of h, x h, x^2 h, ...) are separate entries, each rediscovering (a subspace of) the same space, so the
     count is subtracted several times for one space and a later combination holding a real factor is skipped.
     Reproducer, q = 5 (found by the review of this patch):
         L = ((x^2+3x-3)Q^2 - 4x+3) lclm((4-x)Q - 6x^2, (2x^2-11x+12)Q + 60x^3-18x^2,
                                          (-4x^5+16x^4-3x^3+12x^2)Q - 15000x^6-450x^4, (3x-4)Q - 7x+21)
     loses (3x-4)Q - 7x+21 (returned: nested classes of dimension 1, 2, 3).

Minimal reproducer of 1, q = 2:  L = (Q - 3x).lclm(Q - 5x) = Q^2 - 16 x Q + 30 x^2 is divisible on the right by Q - 3x
and by Q - 5x, yet 0.5's L.right_factors() == [].  Untwisted edge polynomial T^2 - 16 T + 30 (irrational roots); twisted
2 T^2 - 16 T + 30 = 2 (T - 3)(T - 5).  On random lclm's of 2-4 q-hypergeometric operators times random left multipliers
0.5 misses a true factor in about 60% of cases.

THE FIX.  `local_data_at_special_points` below uses the twisted edge polynomials at 0 and at oo and returns every
pairing (gamma0, phi0) x (gammaoo, phioo) as (gamma0, phi0, beta = gammaoo - gamma0, alpha = phioo/phi0), repeated with
the smaller of the two root multiplicities: a superset of the true local types, which only costs extra polynomial-
solution calls and never loses a solution.  Each phi0 is replaced by the least member of its q^Z-class among the roots
at 0 with the same gamma0 (phi0 = phi0' q^k, k >= 0; a type phi0 q^k is x^k times a type phi0, so the ansatz with
phi0' and a degree bound k higher covers it), and alpha is taken against that representative: 0.5's merge then joins
the q-shifted entries into one entry of the right dimension with the largest degree bound.  `right_factors` is 0.5's
own source with the merge line made gamma-aware and the dimension bookkeeping made rank-based: a find subtracts the
RANK GAIN of the classes found so far (order of the lclm of all returned factors), not the number of solutions, and a
find of rank gain 0 (a space already returned) is not returned again.  Subtracting less only prunes less, so this
never skips a combination that 0.5's own bookkeeping, fed correct local data, would search.  0.5's doctests still pass.
Tested: aj/test_ore_patch.py --full, 996 random operators at q in {2, 3, 5} (198 of them with a class of dimension 2
or 3, the review's adversarial families included): 0 missed known factors, 0 non-factors, 0 overlapping classes.  NOT fixed: q = -2 and q = 1/2 still miss ~20% (0.5's q_log /
Fuchs-relation logic assumes q > 1), and q = 3/2 misses factors (0.5's search for factors with singularities only at
0 and oo takes the q-power alpha itself as the degree bound and skips it when it is not an integer).  So the patched
right_factors REFUSES any q outside TRUSTED_Q = {2, 3, 5}, the values the stress tests cover.

`install()` refuses to patch anything but ore_algebra 0.5 with the exact sources this patch was written against
(signature and a hash of each replaced function), and is idempotent.

    import ore_patch; ore_patch.install()          # before any q-case right_factors call
"""
import hashlib, inspect, textwrap
from sage.all import QQ, ZZ, PolynomialRing, binomial
from ore_algebra.tools import q_log

ORE_VERSION = '0.5'
# sha256 of inspect.getsource of the two functions replaced, as shipped in ore_algebra 0.5
SRC_SHA = {'_local_data_at_special_points': 'dee9b075d90937f9', 'right_factors': '0c7e48cef07d2e7d'}
SIG = {'_local_data_at_special_points': '(self) -> list', 'right_factors': '(self, order=1, early_termination=False, infolevel=0)'}
_MERGE_OLD = "u = [u for u in spec[beta] if u[1] == phi and equiv(u[2], alpha)]"
_MERGE_NEW = "u = [u for u in spec[beta] if u[0] == gamma and u[1] == phi and equiv(u[2], alpha)]"
# the find bookkeeping in 0.5's right_factors (stripped lines, in order) and its rank-based replacement
_FIND_OLD = ['info(1, "Factor found.")', 'for u in c:', 'u[1][1] -= len(sols)', 'gamma_phi_d_dim[3] -= len(sols)',
             'factors.append([(rat*p[0]*S - phi*x**gamma*sigma(p[0])).normalize() for p in sols])']
_FIND_NEW = ['_new = [(rat*p[0]*S - phi*x**gamma*sigma(p[0])).normalize() for p in sols]',
             '_gain = _ore_patch_rank_gain(factors, _new)', 'if _gain == 0:', '    continue',
             'info(1, "Factor found.")', 'for u in c:', '    u[1][1] -= _gain', 'gamma_phi_d_dim[3] -= _gain',
             'factors.append(_new)']
TRUSTED_Q = (2, 3, 5)
_installed = False


def check_q(g):
    """The patch is tested only for q in TRUSTED_Q = {2, 3, 5} (q = 3/2, 1/2, -2 are known to miss): refuse anything else."""
    if g not in QQ or QQ(g) not in [QQ(t) for t in TRUSTED_Q]:
        raise ValueError("ore_patch: q-case right_factors is only trusted for q in %s (got q = %s)" % (TRUSTED_Q, g))
    return QQ(g)


def _qexp(q, a):
    """k in ZZ with a = q^k, or None."""
    try: return ZZ(q_log(q, a))
    except (TypeError, ValueError): return None


def _rank_gain(factors, new):
    """How much the first-order operators `new` raise the order of the lclm of all operators in `factors`: the
    dimension of the new solutions beyond the span of those already returned."""
    prev = [f for grp in factors for f in grp]
    def rank(ops): return 0 if not ops else (ops[0] if len(ops) == 1 else ops[0].lclm(*ops[1:])).order()
    return rank(prev + list(new)) - rank(prev)


def _hull_edges(points, lower=True):
    """points: list of (b, v).  Lower hull (at 0: minimise v + gamma b) or upper hull (at oo).
    Returns [(gamma, [b on the edge])] with v_b + gamma b constant on each edge, gamma = -slope."""
    pts = sorted(points)
    sgn = 1 if lower else -1
    hull = []
    for p in pts:
        while len(hull) >= 2:
            (b1, v1), (b2, v2) = hull[-2], hull[-1]
            cross = (v2 - v1) * (p[0] - b1) - (p[1] - v1) * (b2 - b1)
            if sgn * cross >= 0: hull.pop()
            else: break
        hull.append(p)
    edges = []
    for (b1, v1), (b2, v2) in zip(hull, hull[1:]):
        slope = QQ(v2 - v1) / QQ(b2 - b1)
        on = [b for (b, v) in pts if b1 <= b <= b2 and (v - v1) * (b2 - b1) == (v2 - v1) * (b - b1)]
        edges.append((-slope, on))
    return edges


def _edge_roots(op, at_infinity):
    """[(gamma, phi, multiplicity)]: rational nonzero roots of the TWISTED edge polynomials
    sum_b c_b q^(gamma C(b,2)) T^(b - b0), at x = 0 (lower hull of valuations) or x = oo (upper hull of degrees)."""
    x, q = op.parent().is_Q()
    co = op.change_ring(op.parent().base_ring().fraction_field().ring()).normalize().coefficients(sparse=False)
    if at_infinity:
        pts = [(b, c.degree()) for b, c in enumerate(co) if c != 0]
        lead = {b: c.leading_coefficient() for b, c in enumerate(co) if c != 0}
    else:
        pts = [(b, c.valuation()) for b, c in enumerate(co) if c != 0]
        lead = {b: c[c.valuation()] for b, c in enumerate(co) if c != 0}
    T = PolynomialRing(QQ, 'T').gen()
    out = []
    for gamma, bs in _hull_edges(pts, lower=not at_infinity):
        if gamma not in ZZ: continue
        gamma = ZZ(gamma); b0 = min(bs)
        chi = sum(lead[b] * QQ(q) ** (gamma * binomial(b, 2)) * T ** (b - b0) for b in bs)
        for rt, m in chi.roots(QQ):
            if rt != 0: out.append((gamma, rt, m))
    return out


def local_data_at_special_points(self):
    """Replacement for UnivariateQRecurrenceOperatorOverUnivariateRing._local_data_at_special_points (same output
    format: tuples (gamma, phi, beta, alpha)), from the twisted edge polynomials; a superset of the true local types."""
    check_q(self.parent().is_Q()[1])
    q = QQ(self.parent().is_Q()[1])
    zero = _edge_roots(self, False); inf = _edge_roots(self, True)
    rep = {}                                  # (gamma0, phi0) -> least member of phi0 q^Z among the roots at 0
    for g0, p0, _ in zero:
        cls = [p for (g, p, _) in zero if g == g0 and _qexp(q, p0 / p) is not None]
        rep[(g0, p0)] = min(cls, key=lambda p: _qexp(q, p / p0))
    out = []
    for g0, p0, m0 in zero:
        r0 = rep[(g0, p0)]
        for gi, pi, mi in inf:
            for _ in range(min(m0, mi)):
                out.append((g0, r0, gi - g0, pi / r0))
    return out


def _sha(f): return hashlib.sha256(inspect.getsource(f).encode()).hexdigest()[:16]


def _verify():
    """Refuse unless this is ore_algebra 0.5 with the exact functions the patch was written against."""
    from importlib.metadata import version
    import ore_algebra.ore_operator_1_1 as m
    from ore_algebra.q_operator_1_1 import UnivariateQRecurrenceOperatorOverUnivariateRing as QOp
    v = version('ore_algebra')
    if v != ORE_VERSION:
        raise RuntimeError("ore_patch applies to ore_algebra %s only, found %s: check whether the q-case right_factors "
                           "bug is fixed there (aj/test_ore_patch.py) before using it unpatched or porting the patch" % (ORE_VERSION, v))
    fns = {'_local_data_at_special_points': QOp.__dict__.get('_local_data_at_special_points'),
           'right_factors': m.UnivariateOreOperatorOverUnivariateRing.right_factors}
    for name, f in fns.items():
        if f is None or str(inspect.signature(f)) != SIG[name] or _sha(f) != SRC_SHA[name]:
            raise RuntimeError("ore_patch: ore_algebra %s's %s is not the function this patch was written against" % (v, name))
    return m, QOp


def _patched_right_factors(m):
    """0.5's right_factors, recompiled from its own source with the merge at oo made gamma-aware, the dimension
    bookkeeping made rank-based, and refusing q outside TRUSTED_Q."""
    src = textwrap.dedent(inspect.getsource(m.UnivariateOreOperatorOverUnivariateRing.right_factors))
    if src.count(_MERGE_OLD) != 1: raise RuntimeError("ore_patch: merge line not found in right_factors")
    src = src.replace(_MERGE_OLD, _MERGE_NEW)
    lines = src.split('\n')
    at = [i for i, l in enumerate(lines) if l.strip() == _FIND_OLD[0]]
    if len(at) != 1 or [l.strip() for l in lines[at[0]:at[0] + len(_FIND_OLD)]] != _FIND_OLD:
        raise RuntimeError("ore_patch: find bookkeeping not found in right_factors")
    i = at[0]; ind = lines[i][:len(lines[i]) - len(lines[i].lstrip())]
    lines[i:i + len(_FIND_OLD)] = [ind + l for l in _FIND_NEW]
    src = '\n'.join(lines)
    ns = dict(m.__dict__); ns['_ore_patch_rank_gain'] = _rank_gain
    exec(compile(src, '<ore_patch: right_factors>', 'exec'), ns)
    inner = ns['right_factors']

    def right_factors(self, order=1, early_termination=False, infolevel=0):
        check_q(self.parent().is_Q()[1])
        return inner(self, order=order, early_termination=early_termination, infolevel=infolevel)
    right_factors.__doc__ = inner.__doc__
    return right_factors



def _arithmetic_patch():
    """Pin and optimize only scalar multiplicative univariate sigma maps.

    Translation, differential, multivariate and coefficient-changing maps
    retain ore_algebra's original implementation.
    """
    from ore_algebra.ore_algebra import Sigma_class
    try:
        from .ore_arithmetic import scaled_polynomial_shift
    except ImportError:
        from ore_arithmetic import scaled_polynomial_shift
    original=Sigma_class.__call__
    if str(inspect.signature(original))!='(self, p, exp=1)' or _sha(original)!='01d3acb38a59f62e':
        raise RuntimeError('ore_patch: sigma implementation differs from pinned ore_algebra 0.5')
    def fast_call(self,p,exp=1):
        if self.is_identity() or exp==0 or not isinstance(exp,(int,type(ZZ(0)))):
            return original(self,p,exp)
        if '_jonesrec_multiplicative_scale' not in self.__dict__:
            R=self.ring()
            if R.is_field() and not hasattr(R,'ring'):return original(self,p,exp)
            ring=R.ring() if R.is_field() else R
            scale=None
            if hasattr(ring,'ngens') and ring.ngens()==1 and ring.base_ring().is_field():
                x=ring.gen();image=self.dict().get(str(x))
                if image is not None:
                    try:
                        image=ring(image)
                        if image.degree()==1 and image[0]==0 and image[1]:scale=image[1]
                    except (TypeError,ValueError):pass
            self._jonesrec_multiplicative_scale=scale
        scale=self._jonesrec_multiplicative_scale
        if scale is None or self.is_identity() or exp==0:
            return original(self,p,exp)
        return scaled_polynomial_shift(self.ring()(p),scale,int(exp))
    return Sigma_class,fast_call

def install():
    """Patch q-factor completeness and scalar multiplicative sigma arithmetic. Idempotent."""
    global _installed
    if _installed: return
    m, QOp = _verify()
    Sigma,fast_call=_arithmetic_patch()
    Sigma.__call__=fast_call
    QOp._local_data_at_special_points = local_data_at_special_points
    QOp.right_factors = _patched_right_factors(m)
    QOp._ore_patch = 'jonesrec ore_patch (twisted edge polynomials, q-class representatives at 0, gamma-aware merge, rank-based pruning; monomial sigma arithmetic)'
    _installed = True


def installed(): return _installed
