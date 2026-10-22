"""Exact indexed coefficient views, with optional display limits."""
import json
from pathlib import Path

from ._algebra import rings


def _powers(value):
    try:
        return tuple(value)
    except TypeError:
        return (value,)


def fits(values, max_terms=None, max_chars=None):
    """Cheap preflight: never factor or stringify a large polynomial to test size."""
    if max_terms is None and max_chars is None:
        return True
    terms = characters = 0
    for value in values:
        for polynomial in (value.numerator(), value.denominator()):
            for powers, coefficient in polynomial.dict().items():
                terms += 1
                if max_terms is not None and terms > max_terms:
                    return False
                powers = _powers(powers)
                # Upper estimate including signs, variable names and rational digits.
                characters += 12 + sum(len(str(e)) + 4 for e in powers)
                characters += (coefficient.numerator().nbits() + coefficient.denominator().nbits()) // 3 + 2
                if max_chars is not None and characters > max_chars:
                    return False
    return True


def instruction(formula, hint, style):
    if style == 'latex':
        return formula + r'\qquad\text{' + hint.replace('_', r'\_') + '}'
    return formula + '\n' + hint


class Coefficient:
    """An exact coefficient with optional display limits; .op() gives its Sage value.

    operator[i] is a function of Q,q. operator[i][j] is its Q^j coefficient,
    a function of q. Rational functions with nonmonomial Q denominators expose
    numerator() and denominator() instead of claiming a finite Q expansion.
    """
    def __init__(self, value, *, indices=(), part=None, level=1, access=None):
        self._value = value
        self._indices, self._part, self._level = tuple(indices), part, level
        self._access = access

    def op(self):
        return self._value

    def _sage_(self):
        return self._value

    def _label(self):
        if self._access is not None: return self._access
        label = 'operator' + ''.join(f'[{i}]' for i in self._indices)
        return label + ('.' + self._part + '()' if self._part else '')

    def _q_denominator(self):
        by = {}
        for (e, j), c in self._value.denominator().dict().items():
            by.setdefault(j, {})[e] = c
        return by

    def __getitem__(self, degree):
        from .api import integer
        from sage.all import PolynomialRing, QQ
        if self._level != 1:
            raise TypeError('This is already a coefficient in q; use .op() or .serialize().')
        degree = integer(degree, 'Q degree', None)
        denominator = self._q_denominator()
        if len(denominator) != 1:
            raise ValueError('Not a finite Laurent polynomial in Q; inspect .numerator()[j] and .denominator()[j].')
        shift, terms = next(iter(denominator.items()))
        ring = PolynomialRing(QQ, 'q')
        numerator = {e:c for (e,j),c in self._value.numerator().dict().items() if j == degree + shift}
        value = ring.fraction_field()(ring(numerator)) / ring(terms)
        return Coefficient(value, indices=self._indices+(degree,), part=self._part, level=2,
                           access=self._label()+f'[{degree}]')

    def degrees(self):
        """Nonzero Q degrees of a finite Laurent coefficient."""
        if self._level != 1: raise TypeError('This coefficient has no Q variable.')
        denominator = self._q_denominator()
        if len(denominator) != 1: raise ValueError('Inspect numerator() and denominator() separately.')
        shift = next(iter(denominator))
        return tuple(sorted({j-shift for e,j in self._value.numerator().dict()}))

    def numerator(self):
        return Coefficient(self._value.parent()(self._value.numerator()), indices=self._indices,
                           part='numerator', level=self._level, access=self._label()+'.numerator()')

    def denominator(self):
        return Coefficient(self._value.parent()(self._value.denominator()), indices=self._indices,
                           part='denominator', level=self._level, access=self._label()+'.denominator()')

    def pretty(self, *, style='unicode', max_terms=None, max_chars=None):
        if style not in ('unicode','ascii','EQ','latex'): raise ValueError('Unknown display style.')
        from sage.all import latex
        if fits([self._value], max_terms, max_chars):
            result = latex(self._value) if style == 'latex' else str(self._value)
            if max_chars is None or len(result) <= max_chars:
                return result
        return self.summary(style=style)

    def summary(self, *, style='unicode'):
        """Explicitly request the indexed overview instead of the full value."""
        if style not in ('unicode','ascii','EQ','latex'): raise ValueError('Unknown display style.')
        label = self._label()
        if self._level == 2:
            formula = (r'b_{' + ','.join(map(str,self._indices)) + r'}(q)' if style == 'latex' else label)
            return instruction(formula, f'Too large to display; use {label}.serialize("coefficient.json").', style)
        degrees = self.degrees() if len(self._q_denominator()) == 1 else None
        if degrees is None:
            formula = r'a(Q,q)=\frac{N(Q,q)}{D(Q,q)}' if style == 'latex' else label+' = N(Q,q) / D(Q,q)'
            return instruction(formula, f'Inspect {label}.numerator()[j] or {label}.denominator()[j].', style)
        low, high = (min(degrees), max(degrees)) if degrees else (0,0)
        index = self._indices[0] if self._indices else 0
        formula = (rf'a_{{{index}}}(Q,q)=\sum_{{j={low}}}^{{{high}}} b_{{{index},j}}(q)Q^j'
                   if style == 'latex' else f'{label} = sum_{{j={low}}}^{{{high}}} b_j(q) Q^j')
        return instruction(formula, f'Inspect {label}[j] for an individual coefficient in q.', style)

    def serialize(self, path=None):
        """Return lossless sparse JSON, or write it and return its Path."""
        def terms(polynomial):
            return [[list(map(int,_powers(e))), str(c.numerator()), str(c.denominator())]
                    for e,c in sorted(polynomial.dict().items())]
        data = {'schema':'jonesrec.coefficient.v1', 'variables':['q','Q'] if self._level == 1 else ['q'],
                'numerator':terms(self._value.numerator()), 'denominator':terms(self._value.denominator())}
        content = json.dumps(data, indent=2) + '\n'
        if path is None: return content
        path = Path(path).expanduser()
        path.write_text(content)
        return path

    def __repr__(self): return self.pretty()
    def _latex_(self): return self.pretty(style='latex')
    def _repr_latex_(self): return '$' + self._latex_() + '$'
    def __eq__(self, other): return self._value == (other.op() if isinstance(other,Coefficient) else other)
    def __bool__(self): return bool(self._value)
    def __add__(self, other): return self._value + (other.op() if isinstance(other,Coefficient) else other)
    __radd__ = __add__
    def __sub__(self, other): return self._value - (other.op() if isinstance(other,Coefficient) else other)
    def __rsub__(self, other): return other - self._value
    def __mul__(self, other): return self._value * (other.op() if isinstance(other,Coefficient) else other)
    __rmul__ = __mul__
    def __truediv__(self, other): return self._value / (other.op() if isinstance(other,Coefficient) else other)
    def __rtruediv__(self, other): return other / self._value
    def __neg__(self): return -self._value
    def __pow__(self, power): return self._value**power
