"""Exact structural round-trip checks without rational cross multiplication.

Equality of numerator and denominator separately is sufficient for equality
of fractions. This deliberately checks the literal representation preserved
by a save/load round trip; it does not certify any source identity.
"""
from sage.rings.fraction_field_element import FractionFieldElement
from sage.rings.polynomial.polynomial_element import Polynomial
from sage.rings.polynomial.multi_polynomial import MPolynomial
from sage.matrix.matrix0 import Matrix
from sage.modules.free_module_element import FreeModuleElement
from sage.rings.rational import Rational


def literal_equal(a, b):
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(literal_equal(value, b[key]) for key, value in a.items())
    if isinstance(a, (list, tuple)):
        return len(a) == len(b) and all(literal_equal(x, y) for x, y in zip(a, b))
    if isinstance(a, FractionFieldElement):
        return (a.parent() == b.parent() and literal_equal(a.numerator(), b.numerator())
                and literal_equal(a.denominator(), b.denominator()))
    if isinstance(a, Rational):
        return a.numerator() == b.numerator() and a.denominator() == b.denominator()
    if isinstance(a, (Polynomial, MPolynomial, Matrix)):
        return a.parent() == b.parent() and literal_equal(a.dict(), b.dict())
    if isinstance(a, FreeModuleElement):
        return a.parent() == b.parent() and literal_equal(a.list(), b.list())
    return bool(a == b)


def self_test():
    from sage.all import QQ, PolynomialRing, matrix, vector, dumps, loads
    P = PolynomialRing(QQ, ['v','N'])
    F = P.fraction_field()
    v, n = map(F, P.gens())
    Y = PolynomialRing(F, 'Y')
    y = Y.gen()
    f = (v+n)/(v*n+1)
    payload = dict(rows={0:{1:f}}, history=[(0, f)], polynomial=(y-f)**3,
        nested=Y.fraction_field()(y-f)/(y+f),
        matrix=matrix(F, [[f,0],[0,1/f]]), vector=vector(F, [f,0,1/f]))
    restored = loads(dumps(payload))
    assert literal_equal(payload, restored)
    restored['rows'][0][1] += 1
    assert not literal_equal(payload, restored)
    restored = loads(dumps(payload))
    restored['matrix'][0,1] = 1
    assert not literal_equal(payload, restored)
    restored = loads(dumps(payload))
    restored['nested'] += 1
    assert not literal_equal(payload, restored)
    assert not literal_equal([1], (1,))
    assert not literal_equal({1:1}, {2:1})
    print({'literal_serialization_roundtrip': True, 'mutations_rejected': 5})


if __name__ == '__main__':
    self_test()
