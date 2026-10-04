"""Exact opt-in row/matrix arithmetic in a flat three-variable fraction field.

Inputs and outputs remain in the original nested coefficient field. The flat
field is used only for arithmetic; independent certificate replay is required.
"""
from sage.all import PolynomialRing, matrix, vector, QQ
from monic_fraction_units import normalize_fraction_units
from consuming_flat_rows import restore_row_into
import json
import time


class FlatRowAction:
    def __init__(self, nested, trace=False):
        self.K = nested
        self.U = nested.ring()
        self.F = self.U.base_ring()
        self.P = self.F.ring()
        if self.P.ngens() != 2:
            raise ValueError('expected QQ(v,N) as the inner coefficient field')
        self.flat_polynomials = PolynomialRing(self.P.base_ring(),
            list(self.P.variable_names())+[self.U.variable_name()])
        self.G = self.flat_polynomials.fraction_field()
        self.z = self.G(self.flat_polynomials.gen(2))
        self.matrices = {}
        self.trace = trace

    def normalize_flat(self, f):
        # Generic multivariate fractions cancel polynomial gcds, but retain
        # scalar units. Monic denominators prevent their amplification in sums.
        return normalize_fraction_units(self.G(f))

    def lift_coefficient(self, c):
        c = self.F(c)
        def lift(p):
            return self.flat_polynomials({tuple(e)+(0,): a for e,a in p.dict().items()})
        return self.normalize_flat(self.G(lift(c.numerator()))/self.G(lift(c.denominator())))

    def lift_polynomial(self, p):
        return sum((self.lift_coefficient(c)*self.z**i
            for i,c in enumerate(p.list()) if c), self.G.zero())

    def to_flat(self, f):
        f = self.K(f)
        return self.normalize_flat(self.lift_polynomial(f.numerator())/self.lift_polynomial(f.denominator()))

    def from_flat(self, f):
        f = self.normalize_flat(f)
        def lower(p):
            coefficients = {}
            for exponent, scalar in p.dict().items():
                exponent = tuple(exponent)
                degree = exponent[2]
                coefficients[degree] = coefficients.get(degree, self.P.zero()) + self.P({exponent[:2]: scalar})
            return self.U([self.F(coefficients.get(i,0)) for i in range(max(coefficients,default=-1)+1)])
        return self.K(lower(f.numerator()))/self.K(lower(f.denominator()))

    def combine(self, left, right, subtract=False):
        if left.base_ring() != self.K or right.base_ring() != self.K:
            raise ValueError('row combination has the wrong coefficient field')
        if len(left) != len(right):
            raise ValueError('row combination dimensions differ')
        sign = -1 if subtract else 1
        return vector(self.K, [self.from_flat(self.to_flat(a)+sign*self.to_flat(b))
            for a,b in zip(left,right)])

    def equal(self, left, right):
        if len(left) != len(right):
            return False
        return all(self.to_flat(a) == self.to_flat(b) for a,b in zip(left,right))

    def __call__(self, row, original):
        started = time.perf_counter()
        def report(stage):
            if self.trace:
                print(json.dumps(dict(stage=stage, variable=self.U.variable_name(),
                    rows=original.nrows(), columns=original.ncols(),
                    seconds=time.perf_counter()-started)), flush=True)
        if row.base_ring() != self.K:
            raise ValueError('row has the wrong nested fraction field')
        key = id(original)
        cached = self.matrices.get(key)
        report('flat_matrix_action_begin')
        if cached is None or cached[0] is not original:
            transformed = matrix(self.G, original.nrows(), original.ncols(),
                {(i,j): self.to_flat(value) for (i,j),value in original.dict().items() if value}, sparse=True)
            cached = (original, transformed)
            self.matrices[key] = cached
        report('flat_matrix_bound')
        converted = vector(self.G, [self.to_flat(f) for f in row])
        report('flat_row_bound')
        # Sage's sparse matrix product adds fractions without removing scalar
        # units between summands. Normalize every accumulated coefficient.
        result = [self.G.zero() for _ in range(original.ncols())]
        for (i,j), coefficient in cached[1].dict().items():
            if converted[i]:
                result[j] = self.normalize_flat(result[j]+converted[i]*coefficient)
        report('flat_row_product')
        del converted
        answer = restore_row_into(vector(self.K,original.ncols()),result,self.from_flat)
        report('flat_row_restored')
        return answer


def self_test():
    from flat_coefficient_gcd import install_flat_gcd
    P = PolynomialRing(QQ, ['v','N'])
    F = P.fraction_field()
    v,n = map(F,P.gens())
    install_flat_gcd(F)
    checks = 0
    for variable in ['Z','Y']:
        U = PolynomialRing(F,variable)
        K = U.fraction_field()
        z = K(U.gen())
        action = FlatRowAction(K)
        f = (z+(v+n)/(v*n+1))/(z*z+v)
        g = (z-v)/(z+n)
        row = vector(K, [f,g,0])
        data = matrix(K, [[1,z,0,f],[g,0,z,1],[0,1,1,0]])
        expected = row*data
        assert action.from_flat(action.to_flat(f)) == f
        assert action(row,data) == expected
        assert action(row,data) == expected  # replay the cached matrix
        assert action(vector(K,3),data) == vector(K,4)
        bad = matrix(K, data); bad[0,0] += 1
        assert action(row,bad) != expected
        assert action.combine(row,row) == 2*row
        assert action.combine(row,row,subtract=True) == vector(K,3)
        assert action.equal(row, row) and not action.equal(row, vector(K,3))
        huge = QQ(10)**200
        numerator,denominator = action.to_flat(f).numerator(),action.to_flat(f).denominator()
        scaled = action.G(huge*numerator)/action.G(huge*denominator)
        normalized = action.normalize_flat(scaled)
        assert normalized == scaled and normalized.denominator().leading_coefficient() == 1
        assert action.from_flat(normalized) == f
        checks += 10
    print({'flat_matrix_action_checks': checks})


if __name__ == '__main__':
    self_test()
