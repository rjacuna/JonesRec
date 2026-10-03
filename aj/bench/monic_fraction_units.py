"""Canonical scalar units for exact polynomial fractions over QQ.

This is producer arithmetic, not a substitute for certificate replay.
"""


def normalize_fraction_units(f):
    f.reduce()
    denominator = f.denominator()
    leading = denominator.leading_coefficient()
    if leading == 1:
        return f
    inverse = 1/leading
    parent = f.parent()
    return parent(f.numerator()*inverse)/parent(denominator*inverse)


def self_test():
    from sage.all import QQ, PolynomialRing
    checks = 0
    for names in [('v','N'),('v','N','Z')]:
        P = PolynomialRing(QQ,names)
        K = P.fraction_field()
        a,b = P.gens()[:2]
        unit = QQ(10)**200
        scaled = K(unit*(a+b))/K(unit*(a*b+1))
        canonical = normalize_fraction_units(scaled)
        assert canonical == scaled
        assert canonical.denominator().leading_coefficient() == 1
        assert normalize_fraction_units(K.zero()) == 0
        accumulated = canonical
        for _ in range(32):
            accumulated = normalize_fraction_units(accumulated+accumulated)
            assert accumulated.denominator().leading_coefficient() == 1
        assert accumulated == (2**32)*canonical
        assert normalize_fraction_units(canonical+1) != canonical
        checks += 5
    print({'monic_fraction_unit_checks':checks})


if __name__ == '__main__':
    self_test()
