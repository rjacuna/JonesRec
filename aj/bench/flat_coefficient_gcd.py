"""Optional exact flattened gcd backend for univariate polynomials over QQ(v,N).

This is producer arithmetic only. Certificates still require independent replay.
"""
from sage.all import PolynomialRing


def install_flat_gcd(field):
    base = field.ring()
    if base.ngens() != 2:
        raise ValueError('expected a two-variable polynomial coefficient ring')
    flat = PolynomialRing(base.base_ring(), list(base.variable_names()) + ['gcd_aux'])

    def flatten(poly):
        terms = {}
        for degree, coefficient in enumerate(poly.list()):
            for exponent, scalar in base(coefficient).dict().items():
                terms[tuple(exponent) + (degree,)] = scalar
        return flat(terms)

    def gcd(f, g):
        if not f:
            return g.monic() if g else f
        if not g:
            return f.monic()
        result = flatten(f.numerator()).gcd(flatten(g.numerator()))
        coefficients = {}
        for exponent, scalar in result.dict().items():
            exponent = tuple(exponent)
            degree = exponent[-1]
            coefficients[degree] = coefficients.get(degree, base.zero()) + base({tuple(exponent[:-1]): scalar})
        answer = f.parent()([field(coefficients.get(i, 0)) for i in range(max(coefficients)+1)]).monic()
        return answer

    field._gcd_univariate_polynomial = gcd
    return gcd


def self_test():
    from sage.all import QQ
    base = PolynomialRing(QQ, ['v', 'N'])
    field = base.fraction_field()
    v, n = map(field, base.gens())
    install_flat_gcd(field)
    checks = 0
    for variable in ['Z', 'Y']:
        ring = PolynomialRing(field, variable)
        z = ring.gen()
        common = z - (v+n)/(v*n+1)
        f = common*(z+v)/(n+1)
        g = common*(z+n)/(v+1)
        assert f.gcd(g) == common
        assert f % common == 0 and g % common == 0
        assert f.gcd(ring.zero()) == f.monic()
        assert ring.zero().gcd(ring.zero()) == 0
        assert f.gcd(ring(v/n)) == 1
        # Exercise fraction-field cancellation as well as direct gcd calls.
        fractions = ring.fraction_field()
        assert fractions(f)/fractions(g) == fractions((z+v)*(v+1))/((z+n)*(n+1))
        checks += 6
    print({'flat_gcd_checks': checks})


if __name__ == '__main__':
    self_test()
