"""Exact reduction backend for a two-bridge regular longitude action.

This consumes *quantum diagram evaluations*, not a quantization guessed from
classical equations. Lê's slide rows are independent input rows; multiplying
a single relation by y is not a valid replacement. The caller must provide
the actual framed handle-slide and peripheral diagrams for the knot.

Run tests with: sage -python twobridge/test_quantum_longitude.py
"""
from sage.all import QQ, PolynomialRing, matrix, lcm

TX = PolynomialRing(QQ, names=('t', 'x'))
t, x = TX.gens()
K = TX.fraction_field()
Y = PolynomialRing(K, 'y')
y = Y.gen()
Mpoly = PolynomialRing(QQ, 'M')
KM = Mpoly.fraction_field()
M = KM.gen()
TM = PolynomialRing(KM, 't')
FM = TM.fraction_field()
tm = FM.gen()


def from_bracket(poly):
    """Transport the exact two-punctured-disk evaluator to x'=x."""
    return Y(sum(c*K(t)**a*K(x)**(b+bp)*y**d
                 for (a, b, bp, d), c in poly.d.items()))


def residue(coefficient):
    """Specialize t=-1 in Q(t,x), rejecting a pole instead of hiding it."""
    c = K(coefficient)
    num = c.numerator()(t=-1)
    den = c.denominator()(t=-1)
    if den == 0:
        raise ValueError('coefficient has a pole at t=-1')
    return K(num/den)


class SlideReducer:
    """Triangular module reduction from separately evaluated slide rows.

    rows[d] must be a relation with leading y-degree d and leading coefficient
    a nonzero rational multiple of t^a. These are units in the regular ring.
    No claim that the supplied rows are topological relations is inferred.
    """
    def __init__(self, rank, rows):
        self.rank = int(rank)
        if self.rank < 1:
            raise ValueError('positive rank required')
        self.rows = {}
        for degree, row in rows.items():
            degree, row = int(degree), Y(row)
            if degree < self.rank or row.degree() != degree:
                raise ValueError('slide row has the wrong leading degree')
            lc = row.leading_coefficient()
            if not all(len(p.monomials()) == 1 and p.degree(x) == 0
                       for p in (lc.numerator(), lc.denominator())):
                raise ValueError('leading coefficient is not a t-monomial unit')
            for c in row:
                residue(c)
            self.rows[degree] = row/lc

    def reduce(self, value):
        value = Y(value)
        while value.degree() >= self.rank:
            degree = value.degree()
            if degree not in self.rows:
                raise ValueError('missing separately evaluated slide row of degree %s' % degree)
            value -= value.leading_coefficient()*self.rows[degree]
        for c in value:
            residue(c)
        return value

    def columns(self, diagrams):
        """Reduce exactly one independently evaluated peripheral insertion per basis vector."""
        if len(diagrams) != self.rank:
            raise ValueError('one insertion is required for each skein basis vector')
        columns = [self.reduce(p) for p in diagrams]
        return matrix(K, [[p[i] for p in columns] for i in range(self.rank)])


def eigenvalue_extension(coefficient, trace_sign):
    """Use skein meridian x=-(M+M^-1) in the t=-1 trace convention.

    Set trace_sign=+1 only for an explicitly transported trace convention.
    This does not transport the y-basis automatically.
    """
    if trace_sign not in (-1, 1):
        raise ValueError("the meridian eigenvalue convention must have sign +1 or -1")
    c = K(coefficient)
    xm = trace_sign*(M+1/M)
    def substitute(poly):
        return sum(FM(a)*tm**i*FM(xm)**j
                   for (i, j), a in poly.dict().items())
    return substitute(c.numerator())/substitute(c.denominator())


def oriented_longitude(trace10, trace11, trace_sign, boundary_sign=1):
    """Recover L from two peripheral slopes, not just the unoriented trace.

    Convention Phi(a,b)=t^(-ab)(L^a mu^b+L^(-a) mu^(-b)), L mu=t^2 mu L.
    Here mu=trace_sign*M, x=mu+mu^-1. Consequently T10=L+L^-1 and
    T11=t*(mu L+mu^-1 L^-1). The returned L is in this quantum-torus
    convention; no spin/sign or longitude-orientation conversion is inferred.
    Set boundary_sign=-1 for the outward convention used by le_geometry:
    then L mu=t^-2 mu L and T11=t^-1(mu L+mu^-1 L^-1).
    Each input matrix records action on basis vectors; coefficients of a
    general vector must then be acted on semilinearly by sigma(M)=t^2 M.
    """
    if boundary_sign not in (-1,1):
        raise ValueError('boundary orientation sign must be +1 or -1')
    if trace10.dimensions() != trace11.dimensions():
        raise ValueError('slope matrices must have the same dimensions')
    u = trace10.apply_map(lambda c: eigenvalue_extension(c, trace_sign))
    v = trace11.apply_map(lambda c: eigenvalue_extension(c, trace_sign))
    mu = FM(trace_sign*M)
    result = (v/tm**boundary_sign-u/mu)/(mu-1/mu)
    for c in result.list():
        if c.denominator()(-1) == 0:
            raise ValueError('oriented longitude matrix has a pole at t=-1')
    return result


def shift_meridian(coefficient, boundary_sign=1):
    """Exact M -> t^(2*sign) M without termwise fraction normalization.

    Clear coefficient denominators with the same polynomial for numerator
    and denominator. Its substituted factor cancels. Transport exponents,
    remove Laurent t powers, and normalize the resulting fraction once.
    """
    if boundary_sign not in (-1,1):
        raise ValueError('boundary orientation sign must be +1 or -1')
    c = FM(coefficient)
    if not c: return FM(0)
    numerator,denominator = c.numerator(),c.denominator()
    common = lcm([a.denominator() for p in (numerator,denominator) for a in p.list()])
    step = 2*boundary_sign
    def transport(poly):
        terms = {}
        for i,a in enumerate(poly.list()):
            if not a: continue
            multiplier,remainder = common.quo_rem(a.denominator())
            if remainder: raise ArithmeticError('coefficient denominator did not divide lcm')
            for j,value in (a.numerator()*multiplier).dict().items():
                row = terms.setdefault(i+step*j,{})
                row[j] = row.get(j,0)+value
        low = min(terms)
        return TM({exponent-low:KM(Mpoly(row)) for exponent,row in terms.items()}),low
    top,top_power = transport(numerator)
    bottom,bottom_power = transport(denominator)
    power = top_power-bottom_power
    if power >= 0: top *= TM.gen()**power
    else: bottom *= TM.gen()**(-power)
    return FM(top)/FM(bottom)


def laurent_sum(terms):
    """Construct sum(c*t^i*M^j) without normalizing every added monomial."""
    from operator import index
    terms = {(index(i),index(j)):QQ(c) for (i,j),c in terms.items() if c}
    if not terms: return FM(0)
    t_floor = min(0,min(i for i,j in terms))
    m_floor = min(0,min(j for i,j in terms))
    rows = {}
    for (i,j),c in terms.items(): rows.setdefault(i-t_floor,{})[j-m_floor] = c
    numerator = TM({i:KM(Mpoly(row)) for i,row in rows.items()})
    return FM(numerator)/(tm**(-t_floor)*FM(M)**(-m_floor))


def rational_dot(left, right, *, equals=None):
    """Clear denominators once for an exact dot product or equality test.

    Inputs remain normalized field elements. Products stay polynomial until
    the final division; equality-only callers never construct that fraction.
    This is local denominator clearing, not a shared-denominator orbit.
    """
    left, right = list(left), list(right)
    if len(left) != len(right):
        raise ValueError('dot product dimensions differ')
    parts = []
    for a, b in zip(left, right):
        a, b = FM(a), FM(b)
        if a and b:
            parts.append((a.numerator()*b.numerator(),
                          a.denominator()*b.denominator()))
    if equals is not None:
        target = FM(equals)
        if target:
            parts.append((-target.numerator(), target.denominator()))
    if not parts:
        return True if equals is not None else FM(0)
    common = lcm(list({d for _, d in parts}))
    numerator = TM.zero()
    for top, bottom in parts:
        quotient, remainder = common.quo_rem(bottom)
        if remainder:
            raise ArithmeticError('dot product denominator did not divide lcm')
        numerator += top*quotient
    if equals is not None:
        return not numerator
    return FM(numerator)/FM(common)


def inverse_identity_column(left, right, column, boundary_sign):
    """Check one semilinear product column without normalizing its entries."""
    shifted = [shift_meridian(c,boundary_sign) for c in right.column(column)]
    return all(rational_dot(left.row(i),shifted,equals=int(i==column))
               for i in range(left.nrows()))


def semilinear_apply(longitude, vector, boundary_sign=1):
    """Apply D*sigma with sigma(M)=t^(2*boundary_sign)*M."""
    if boundary_sign not in (-1,1):
        raise ValueError('boundary orientation sign must be +1 or -1')
    return longitude*vector.apply_map(lambda c:shift_meridian(c,boundary_sign))


def evaluate_slide(left_curves, right_curves, basis_curves):
    """Evaluate the two framed slide closures with the basis link retained.

    These diagrams must be supplied in the two-punctured disk geometry.
    In particular this does not replace a slide action by polynomial multiplication.
    """
    from skein2disk import bracket
    return (from_bracket(bracket(list(left_curves)+list(basis_curves)))
            - from_bracket(bracket(list(right_curves)+list(basis_curves))))


def evaluate_insertion(peripheral_curves, basis_curves):
    """Evaluate a framed peripheral insertion before any quotient reduction."""
    from skein2disk import bracket
    return from_bracket(bracket(list(peripheral_curves)+list(basis_curves)))
