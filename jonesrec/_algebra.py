"""Exact public E,Q conventions and a restricted expression reader."""
import ast
from functools import lru_cache


@lru_cache(None)
def rings():
    try:
        from sage.all import PolynomialRing, QQ
        from ore_algebra import OreAlgebra
    except ImportError as exc:
        raise ImportError('JonesRec operator arithmetic requires SageMath and ore_algebra.') from exc
    ring = PolynomialRing(QQ, names=('q', 'Q'))
    field = ring.fraction_field()
    q, Q = map(field, ring.gens())
    algebra = OreAlgebra(field, ('E', {ring.gen(1): ring.gen(0)*ring.gen(1)}, {}))
    return field, q, Q, algebra


@lru_cache(None)
def polynomial_rings():
    """Native coefficient towers for the normal form sum a_i(Q,q) E^i."""
    from sage.all import LaurentPolynomialRing, PolynomialRing, QQ
    base = LaurentPolynomialRing(QQ, 'q')
    Qpoly = PolynomialRing(base, 'Q')
    rational_base = base.fraction_field()
    rational_Qpoly = PolynomialRing(rational_base, 'Q')
    return (Qpoly, LaurentPolynomialRing(base, 'Q'), rational_Qpoly,
            LaurentPolynomialRing(rational_base, 'Q'), rational_Qpoly.fraction_field())


def operator_polynomial(coefficients):
    """Exact native polynomial presentation; E remains the rightmost variable.

    This is the normal-form presentation, not a replacement for Ore
    multiplication. Extend the coefficient ring only when denominators require it.
    """
    from sage.all import PolynomialRing
    candidates = polynomial_rings()
    Qpoly = candidates[0]
    base = Qpoly.base_ring()
    def convert(polynomial):
        terms = {}
        for (e,j),c in polynomial.dict().items():
            terms.setdefault(int(j), {})[int(e)] = c
        return Qpoly({j:base(values) for j,values in terms.items()})
    values = [convert(a.numerator()) / convert(a.denominator()) for a in coefficients]
    for coefficient_ring in candidates:
        try:
            converted = [coefficient_ring(a) for a in values]
        except (TypeError, ValueError):
            continue
        return PolynomialRing(coefficient_ring, 'E')(converted)
    raise TypeError('Cannot represent the operator coefficients exactly.')


def read_expression(text, names, coerce):
    """Read rational expressions only: no calls, attributes, subscripts, or eval."""
    root=ast.parse(str(text).replace('^', '**'), mode='eval').body
    values={};stack=[(root,False)]
    while stack:
        node,ready=stack.pop()
        if isinstance(node, ast.Constant) and type(node.value) is int:
            values[id(node)]=coerce(node.value)
        elif isinstance(node, ast.Name) and node.id in names:
            values[id(node)]=names[node.id]
        elif isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
            if not ready:stack.extend([(node,True),(node.operand,False)]);continue
            value=values.pop(id(node.operand))
            values[id(node)]=-value if isinstance(node.op,ast.USub) else value
        elif isinstance(node, ast.BinOp) and isinstance(node.op,(ast.Add,ast.Sub,ast.Mult,ast.Div,ast.Pow)):
            if not ready:stack.extend([(node,True),(node.right,False),(node.left,False)]);continue
            left,right=values.pop(id(node.left)),values.pop(id(node.right))
            if isinstance(node.op, ast.Add): result=left+right
            elif isinstance(node.op, ast.Sub): result=left-right
            elif isinstance(node.op, ast.Mult): result=left*right
            elif isinstance(node.op, ast.Div): result=left/right
            else:
                from sage.all import ZZ
                exponent = ZZ(right)
                if coerce(exponent) != right: raise ValueError('Exponent must be an integer.')
                result=left**exponent
            values[id(node)]=result
        else:raise ValueError('Only exact rational expressions in ' + ', '.join(names) + ' are accepted.')
    return values[id(root)]


def read_coefficient(value):
    field, q, Q, _ = rings()
    if isinstance(value, str):
        return read_expression(value, {'q': q, 'Q': Q}, field)
    try:
        return field(value)
    except (TypeError, ValueError):
        # Sage does not always flatten nested Laurent/rational polynomial
        # towers automatically. Map their generators by name, exactly.
        def flatten(a):
            from sage.all import QQ
            if a in QQ: return field(QQ(a))
            names = a.parent().variable_names()
            if names not in (('q',), ('Q',)):
                raise TypeError('Expected a coefficient in q and Q.')
            if hasattr(a, 'dict'):
                generator = q if names == ('q',) else Q
                return sum((flatten(c)*generator**int(e) for e,c in a.dict().items()), field(0))
            return flatten(a.numerator()) / flatten(a.denominator())
        return flatten(value)


def laurent(value):
    from sage.all import LaurentPolynomialRing, ZZ
    ring = LaurentPolynomialRing(ZZ, 'q')
    if isinstance(value, dict):
        def exact_integer(x):
            if isinstance(x, str):
                import re
                if not re.fullmatch(r'[+-]?\d+', x): raise ValueError('Expected an integer.')
                return ZZ(x)
            if isinstance(x, (bool, float)): raise ValueError('Expected an exact integer.')
            result=ZZ(x)
            if result != x: raise ValueError('Expected an exact integer.')
            return result
        out={}
        for exponent,coefficient in value.items():
            exponent,coefficient=exact_integer(exponent),exact_integer(coefficient)
            out[exponent]=out.get(exponent,0)+coefficient
        return ring(out)
    if isinstance(value, str): return read_expression(value, {'q': ring.gen()}, ring)
    return ring(value)


def wire_laurent(value):
    return {str(e): int(c) for e, c in laurent(value).dict().items()}


def encode_coefficients(coefficients):
    return [str(c) for c in coefficients]


def matrix(data, *, peripheral=False):
    from sage.all import PolynomialRing, QQ, matrix as sage_matrix
    if peripheral:
        base = PolynomialRing(QQ, 'M').fraction_field()
        field = PolynomialRing(base, 't').fraction_field()
        names = {'t': field.gen(), 'M': field(base.gen())}
    else:
        field = PolynomialRing(QQ, names=('t', 'x')).fraction_field()
        names = dict(zip(('t', 'x'), map(field, field.ring().gens())))
    return sage_matrix(field, [[read_expression(c, names, field) for c in row] for row in data])
