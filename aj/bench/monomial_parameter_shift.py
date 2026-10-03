"""Exact Ore parameter shifts by sparse monomial transport.

For a two-variable rational field K(v,N), transport N to v^steps*N.
This avoids evaluating a large polynomial as a sum of polynomial powers.
It is producer arithmetic; independent identities still need certificates.
"""
class ParameterShift:
    def __init__(self, field, steps=1):
        if not isinstance(steps, int):
            raise ValueError('shift exponent must be an integer')
        self.field = field
        self.ring = field.ring()
        if self.ring.ngens() != 2:
            raise ValueError('expected a two-variable rational coefficient field')
        self.steps = steps
        self.v = field(self.ring.gen(0))

    def transport(self, polynomial):
        terms = [(tuple(e)[0]+self.steps*tuple(e)[1], tuple(e)[1], c)
            for e,c in polynomial.dict().items()]
        minimum = min([0]+[i for i,j,c in terms])
        return self.ring({(i-minimum,j): c for i,j,c in terms}), minimum

    def __call__(self, value):
        value = self.field(value)
        if not self.steps or not value:
            return value
        numerator, numerator_shift = self.transport(value.numerator())
        denominator, denominator_shift = self.transport(value.denominator())
        return (self.field(numerator)/self.field(denominator) *
            self.v**(numerator_shift-denominator_shift))


def self_test():
    from sage.all import QQ, PolynomialRing
    import time
    ring = PolynomialRing(QQ, ['v', 'N']); field = ring.fraction_field()
    v,N = map(field,ring.gens())
    values = [field.zero(), field.one(), v/N,
        (v**3+N**4+v*N)/(v**2*N+1), (N+1)/(v-N),
        field(ring({(i,j): QQ((-1)**i*(i+j+1))/(j+1)
            for i in range(9) for j in range(8)}))/(v**3+N+1)]
    checks = 0
    for steps in [-2,-1,0,1,2]:
        action = ParameterShift(field,steps)
        inverse = ParameterShift(field,-steps)
        for value in values:
            reference = field(value.numerator()(v,v**steps*N))/value.denominator()(v,v**steps*N)
            assert action(value) == reference
            assert inverse(action(value)) == value
            checks += 2
    polynomial = ring({(i,j): QQ(i+j+1)/(j+1)
        for i in range(20) for j in range(30)})
    value = field(polynomial)
    start = time.perf_counter(); reference = field(polynomial(v,v*N))
    substitution_seconds = time.perf_counter()-start
    start = time.perf_counter(); transported = ParameterShift(field)(value)
    transport_seconds = time.perf_counter()-start
    assert transported == reference
    print({'exact_shift_checks': checks+1, 'benchmark_terms': len(polynomial.dict()),
        'substitution_seconds': substitution_seconds, 'transport_seconds': transport_seconds})


if __name__ == '__main__':
    self_test()
