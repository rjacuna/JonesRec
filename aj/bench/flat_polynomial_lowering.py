"""Bulk coefficient regrouping for flat producer polynomial arithmetic.

Construct each inner polynomial once instead of copying it for every term.
This changes representation only; it supplies no annihilation certificate.
"""


def lower_coefficients(polynomial, inner_ring):
    """Return sparse outer-degree -> inner-polynomial coefficients."""
    if polynomial.parent().ngens() != inner_ring.ngens() + 1:
        raise ValueError('flat and inner polynomial dimensions differ')
    if polynomial.base_ring() != inner_ring.base_ring():
        raise ValueError('flat and inner scalar rings differ')
    grouped = {}
    for exponent, scalar in polynomial.dict().items():
        exponent = tuple(exponent)
        grouped.setdefault(exponent[-1], {})[exponent[:-1]] = scalar
    return {degree: inner_ring(terms) for degree, terms in grouped.items()}


def self_test():
    from sage.all import PolynomialRing, QQ
    import time
    inner = PolynomialRing(QQ, ['v', 'N'])
    flat = PolynomialRing(QQ, ['v', 'N', 'Z'])
    checks = 0
    def original(polynomial):
        answer = {}
        for exponent, scalar in polynomial.dict().items():
            exponent = tuple(exponent)
            degree = exponent[-1]
            answer[degree] = answer.get(degree, inner.zero()) + inner({exponent[:-1]: scalar})
        return answer
    cases = [flat.zero(), flat.one(), flat.gen(2)**127,
        flat({(i, j, (i+j)%7): QQ((-1)**i*(i+j+1))/(j+1)
              for i in range(12) for j in range(9)})]
    for polynomial in cases:
        coefficients = lower_coefficients(polynomial, inner)
        assert coefficients == original(polynomial)
        rebuilt = flat({tuple(exponent)+(degree,): scalar
            for degree, coefficient in coefficients.items()
            for exponent, scalar in coefficient.dict().items()})
        assert rebuilt == polynomial
        checks += 2
    try:
        lower_coefficients(flat.one(), PolynomialRing(QQ, ['v']))
    except ValueError:
        checks += 1
    else:
        raise AssertionError('dimension mismatch accepted')
    polynomial = flat({(i,j,0): QQ(i+j+1)/(j+1)
        for i in range(40) for j in range(40)})
    start = time.perf_counter(); reference = original(polynomial)
    original_seconds = time.perf_counter()-start
    start = time.perf_counter(); bulk = lower_coefficients(polynomial, inner)
    bulk_seconds = time.perf_counter()-start
    assert bulk == reference
    checks += 1
    print({'bulk_lowering_checks': checks, 'benchmark_terms': len(polynomial.dict()),
        'original_seconds': original_seconds, 'bulk_seconds': bulk_seconds})


if __name__ == '__main__':
    self_test()
