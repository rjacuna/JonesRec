"""Exact Ore right division over Q(q,Q), with polynomial certificate output.

Run under Sage. This is an untrusted producer: reduce_window's Lean exporter
checks the denominator-cleared identity independently. No ore_algebra factor
completeness assumption is used here.
"""
from sage.all import QQ, ZZ, PolynomialRing, lcm
from reduce_window import operator

R = PolynomialRing(QQ, names=('q', 'Q'))
q, Q = R.gens()
K = R.fraction_field()


def coefficients(P):
    P = operator(P)
    out = [K(0)] * (1 + max((b for b, _, _ in P), default=-1))
    for (b, j, e), c in P.items():
        out[b] += K(c) * K(q) ** e * K(Q) ** j
    return out


def shifted(a, n):
    return K(a.numerator()(q, q ** n * Q)) / K(a.denominator()(q, q ** n * Q))


def polynomial_rows(coeffs):
    out = {}
    for b, p in enumerate(coeffs):
        for (e, j), c in R(p).dict().items():
            if c.denominator() != 1:
                raise ValueError('nonintegral coefficient after denominator clearing')
            if c:
                out[b, int(j), int(e)] = int(c)
    return out


def right_factor_certificate(P, B):
    """Return (T,B,D) with T B = D P, or None if B is not a right factor."""
    P, B = operator(P), operator(B)
    if not P or not B:
        raise ValueError('nonzero operators required')
    r, b = coefficients(P), coefficients(B)
    k = len(b) - 1
    t = [K(0)] * max(1, len(r) - k)
    while r and r[-1] == 0:
        r.pop()
    while len(r) > k:
        s = len(r) - 1 - k
        a = r[-1] / shifted(b[-1], s)
        t[s] += a
        for i, bi in enumerate(b):
            r[s + i] -= a * shifted(bi, s)
        while r and r[-1] == 0:
            r.pop()
    if r:
        return None
    D = R(lcm([a.denominator() for a in t]))
    tp = [R(K(D) * a) for a in t]
    integer = lcm([c.denominator() for p in [D] + tp for c in p.coefficients()])
    T = polynomial_rows([integer * p for p in tp])
    scale = polynomial_rows([integer * D])
    return T, B, scale
