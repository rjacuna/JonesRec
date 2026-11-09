"""Recover the reduced forward action from U,V directly over Q(q,Q).

The source variable x is the meridian trace alpha, not a shift.  For the
standard gamma^j basis, U is even in alpha and V is odd.  Substitute
alpha^2=(1+Q)^2/Q in U and V/alpha separately.  No meridian eigenvalue
or square root of Q is introduced.  The basis gamma^j is rescaled
by t^(2j), and q=t^-4.  E always advances the color by one.
"""
from functools import lru_cache

from sage.all import QQ, PolynomialRing, matrix, vector


@lru_cache(None)
def source_rings():
    trace_ring = PolynomialRing(QQ, names=('t', 'x'))
    coefficient_ring = PolynomialRing(QQ, names=('t', 'Q'))
    return trace_ring.fraction_field(), coefficient_ring.fraction_field()


def _trace(value, *, odd):
    """Substitute in an even trace, or divide an odd trace by alpha first."""
    from jonesrec._algebra import read_expression
    source, target = source_rings()
    t, x = map(source, source.ring().gens())
    value = read_expression(value, {'t': t, 'x': x}, source) if isinstance(value, str) else source(value)
    if not value:
        return target.zero()
    tt, Q = map(target, target.ring().gens())
    square = (1+Q)**2/Q
    def substitute(part):
        parity = {int(j) % 2 for i, j in part.dict()}
        if len(parity) != 1:
            raise ValueError('Direct Q recovery requires U even and V odd in the meridian trace.')
        parity = parity.pop()
        result = sum((target(c)*tt**int(i)*square**((int(j)-parity)//2)
                      for (i, j), c in part.dict().items()), target.zero())
        return result, parity
    numerator, np = substitute(value.numerator())
    denominator, dp = substitute(value.denominator())
    if (np-dp) % 2 != int(odd):
        raise ValueError('Direct Q recovery requires U even and V odd in the meridian trace.')
    result = numerator/denominator
    # The rational function can have an odd denominator.  Removing one
    # alpha then contributes alpha^-2, rather than introducing a root.
    if odd and np-dp == -1:
        result /= square
    return result


def _descend_t(value):
    """Descend t^4=q^-1 exactly, checking the coefficient character."""
    from jonesrec._algebra import rings
    field, q, Q, _ = rings()
    if not value:
        return field.zero()
    top, bottom = value.numerator(), value.denominator()
    a, b = next(iter(top.dict()))[0], next(iter(bottom.dict()))[0]
    def convert(part, offset):
        if any((int(i)-offset) % 4 for i, j in part.dict()):
            raise ValueError('Direct Q action does not descend under q=t^-4 after the basis rescaling.')
        return sum((field(c)*q**(-(int(i)-offset)//4)*Q**int(j)
                    for (i, j), c in part.dict().items()), field.zero())
    if (a-b) % 4:
        raise ValueError('Direct Q action has a nontrivial t framing character.')
    result = q**(-(a-b)//4)*convert(top,a)/convert(bottom,b)
    target = source_rings()[1]
    tt, QQvar = map(target, target.ring().gens())
    def restore(part):
        return sum((target(c)*tt**(-4*int(i))*QQvar**int(j)
                    for (i,j),c in part.dict().items()),target.zero())
    if restore(result.numerator())/restore(result.denominator()) != value:
        raise ArithmeticError('Direct Q coefficient round trip failed.')
    return result


def substitute_uv(source, *, mirror=False):
    """Return separately normalized U and V/alpha matrices over Q(q,Q).

    For d=j-i, A_ij=t^(2+2d) U_ij and B_ij=t^(3+2d) (V/alpha)_ij.
    Substitute alpha^2=(1+Q)^2/Q and t^4=q^-1.  For the mirror, first
    invert t in U,V and use t^(1+2d) for B.  These powers include the
    change to basis t^(2j) gamma^j and the reduced-Jones normalization.
    """
    from jonesrec._algebra import rings
    U, V = source['U'], source['V']
    rank = len(U)
    if not rank or len(V) != rank or any(len(row) != rank for A in (U,V) for row in A):
        raise ValueError('U and V must be nonempty square matrices of the same dimension.')
    target = source_rings()[1]
    t, Q = map(target, target.ring().gens())
    def entry(i,j,odd):
        value = _trace((V if odd else U)[i][j],odd=odd)
        if mirror:
            value = value.subs({t:1/t})
        power = (1 if mirror else 3) if odd else 2
        return _descend_t(t**(power+2*(j-i))*value)
    return tuple(matrix(rings()[0],rank,rank,lambda i,j:entry(i,j,odd))
                 for odd in (False,True))


def forward_action(source, *, mirror=False):
    """Construct the reduced forward action entirely over Q(q,Q)."""
    from jonesrec._algebra import rings
    _,q,Q,_ = rings()
    A,B = substitute_uv(source,mirror=mirror)
    return ((-Q*A+(1+Q)*B) if mirror else (A-(1+Q)*B))/(Q-1/q)


def calibrate(raw, honest, geo, handedness=None):
    """Fix handedness using U and independent J(2), without an eigenvalue.

    Evaluate the first trace recurrence at k=0: alpha=delta and
    C(1)=(U(delta)^T C(0)-delta C(0))/beta(1), with C(0)[i]=delta^i.
    Only its empty-skein component is needed for J(2).
    """
    from jonesrec._algebra import read_expression
    source,_ = source_rings()
    st,x = source.gens()
    T = PolynomialRing(QQ,'t').fraction_field()
    t = T.gen(); q = t**-4; delta = -t**2-t**-2
    expected = sum((T(c)*t**(-4*int(e)) for e,c in honest.items()),T.zero())
    column = [read_expression(row[0],{'t':st,'x':x},source) for row in raw]
    matches = []
    for mirror in (False,True):
        def evaluate(value):
            tt = 1/t if mirror else t
            return T(value.numerator()(tt,delta))/T(value.denominator()(tt,delta))
        first = (sum((evaluate(v)*delta**i for i,v in enumerate(column)),T.zero())-delta)
        first /= -(q-1/q)*(t**-6-t**6)
        if 1+(q**2+q**-2-q-q**-1)*first == expected:
            matches.append(mirror)
    if not matches:
        raise ValueError('no geometric handedness matches independent honest J(2)')
    selected = matches[0]
    justification = 'unique independent J(2) match'
    if handedness is not None:
        if handedness not in ('plain','mirror'):
            raise ValueError('handedness must be plain or mirror')
        selected = handedness == 'mirror'
        if selected not in matches:
            raise ValueError('explicit handedness conflicts with honest J(2)')
        justification = 'explicit trusted geometric handedness'
    elif len(matches)>1:
        p,b = geo['presentation']
        if (b*b+1)%p:
            raise ValueError('ambiguous J(2); supply independently established handedness')
        justification = 'Schubert amphichirality criterion b^2=-1 mod p'
    return selected,{'honest_J2':[[e,c] for e,c in sorted(honest.items())],
                     'matching_mirrors':matches,'justification':justification}


def shift(value):
    from jonesrec._algebra import rings
    field,q,Q,_ = rings()
    value=field(value)
    return field(value.numerator()(q,q*Q))/field(value.denominator()(q,q*Q))


def cyclic_relation(action):
    """Find and verify the first dependence of the empty-skein orbit."""
    field=action.base_ring()
    rank=action.nrows()
    state=vector(field,[1]+[0]*(rank-1))
    columns=[state]
    for order in range(1,rank+1):
        state=action*columns[-1].apply_map(shift)
        basis=matrix(field,columns).transpose()
        extended=basis.augment(state.column())
        if extended.rank()==order:
            solution=basis.solve_right(state)
            coefficients=list(-solution)+[field.one()]
            residual=sum((coefficients[i]*columns[i] for i in range(order)),vector(field,rank))+state
            if residual:
                raise ArithmeticError('Direct Q cyclic relation has a nonzero empty-skein residual.')
            return coefficients,basis
        columns.append(state)
    raise ArithmeticError('Finite-dimensional forward orbit has no dependence.')
