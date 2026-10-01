"""Exact local-class enumeration, not a concrete coverage certificate.

The input must supply correct edge factors and orbit determinantal divisors.
Use the conservative endpoint bounds of the existing Theorem 7 route. No
rank search, sample rejection, or irreducibility assertion proves those inputs.
This moves the saved-data diagnostic off the untracked casmin experiment.
"""
import itertools
from sage.all import QQ


def qlog(g, r):
    """Return the exact integer t with r=g^t, or None (integer g>=2)."""
    if int(g) != g or g < 2:
        raise ValueError('integer q specialization at least two required')
    g = int(g)
    r = QQ(r)
    if r <= 0:
        return None
    t = 0
    num, den = r.numerator(), r.denominator()
    while num % g == 0:
        num //= g
        t += 1
    while den % g == 0:
        den //= g
        t -= 1
    return t if num == 1 and den == 1 else None


def submultisets(roots, k):
    if k < 0 or any(f.degree() <= 0 or m < 0 for _, f, m in roots):
        raise ValueError('nonnegative order and positive-degree edge factors required')
    def rec(i, left):
        if i == len(roots):
            if left == 0:
                yield ()
            return
        degree = roots[i][1].degree()
        for t in range(min(left // degree, roots[i][2]) + 1):
            for rest in rec(i + 1, left - t * degree):
                yield (t,) + rest
    return list(rec(0, k))


def edge_data(roots, mults, g, n, k, at_inf):
    slopes, phi = [], QQ(1)
    for (slope, f, _), t in zip(roots, mults):
        if not f[0]:
            raise ValueError('nonzero endpoint roots required')
        slopes += [slope] * (t * f.degree())
        phi *= ((-1) ** f.degree() * f[0] / f.leading_coefficient()) ** t
    ordered = sorted(slopes, reverse=not at_inf)
    tau = sum(i * v for i, v in enumerate(ordered))
    bound = (n-k) * sum(max(v if at_inf else -v, 0) for v in slopes)
    return sum(slopes), phi * QQ(g) ** tau, int(bound)


def enumerate_candidates(loc, k, require_nonnegative_degree=True):
    """Enumerate every compatible supplied local class and conservative degree."""
    g, n = loc['g'], loc['n']
    qlog(g, 1)  # Validate before any loops, including empty class universes.
    if not 0 < k < n:
        raise ValueError('proper positive factor order required')
    r0, ri = loc['roots0'], loc['rootsoo']
    zero = [(m,) + edge_data(r0, m, g, n, k, False) for m in submultisets(r0, k)]
    infinity = [(m,) + edge_data(ri, m, g, n, k, True) for m in submultisets(ri, k)]
    orbits = list(loc['orbits'].items())
    ranges = [range(ob['div'][k]['lo'], ob['div'][k]['hi']+1) for _, ob in orbits]
    count = 1
    for values in ranges:
        count *= len(values)
    stats = dict(S0=len(zero), Soo=len(infinity), growth_vectors=count,
                 triples=0, fuchs_ok=0, qpower_ok=0, d_ok=0)
    candidates = []
    for growth in itertools.product(*ranges):
        degreeD, rho, shift = 0, QQ(1), 0
        for (_, ob), exponent in zip(orbits, growth):
            o, div = ob['o'], ob['div'][k]
            poles = [max(0, -max(div['dL'][j]-exponent, div['dR'][j]))
                     for j in range(o['a']+1, o['b']+1)]
            degreeD += ob['deg'] * sum(poles)
            if not ob['rho']:
                raise ValueError('nonzero orbit infinity coefficient required')
            rho *= ob['rho'] ** exponent
            shift += exponent * ob['deg']
        for m0, gamma0, phi0, mu in zero:
            compatible = []
            for mi, gammaI, phiI, delta in infinity:
                stats['triples'] += 1
                if gammaI != gamma0 + shift:
                    continue
                stats['fuchs_ok'] += 1
                t = qlog(g, phiI / (phi0 * rho))
                if t is None:
                    continue
                stats['qpower_ok'] += 1
                degree = degreeD + mu + delta + t
                if degree < 0 and require_nonnegative_degree:
                    continue
                if degree >= 0:
                    stats['d_ok'] += 1
                compatible.append((mi, degree))
            if compatible:
                candidates.append(dict(S0=m0, gamma0=gamma0, phi0=phi0, mu=mu,
                    growth=growth, d=max(d for _, d in compatible), degD=degreeD,
                    Soo=compatible))
    return candidates, stats
