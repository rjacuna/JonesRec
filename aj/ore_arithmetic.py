"""Exact coefficient arithmetic shared by the runtime Ore patch and certifiers.

E Q=q Q E. Fractions entering the fast shifts must be reduced. The maps are
field automorphisms, so reindexing preserves coprimality up to cleared units.
"""
from sage.all import lcm


def symbolic_q_shift(c, steps=1):
    """sigma^steps on a two-variable field: (a,b) -> (a+steps*b,b)."""
    if not c or not steps:
        return c
    ring=c.parent().ring()
    if ring.ngens()!=2:
        raise ValueError('two coefficient variables required')
    parts=[c.numerator().dict(),c.denominator().dict()]
    low=min(a+steps*b for part in parts for a,b in part)
    polys=[ring({(a+steps*b-low,b):v for (a,b),v in part.items()}) for part in parts]
    return type(c)(c.parent(),polys[0],polys[1],coerce=False,reduce=False)


def scaled_polynomial_shift(c, scale, steps=1):
    """sigma(Q)=scale*Q with constant scale over a univariate base field."""
    parent=c.parent();fraction=parent.is_field()
    ring=parent.ring() if fraction else parent
    multiplier=scale**steps
    def shift_poly(p):
        return ring({i:v*multiplier**i for i,v in p.dict().items()})
    if fraction:
        return type(c)(parent,shift_poly(c.numerator()),shift_poly(c.denominator()),
                       coerce=False,reduce=False)
    return shift_poly(c)


def polynomial_zero_sum(terms):
    """Check a rational sum as ONE polynomial identity after clearing poles."""
    terms=[c for c in terms if c]
    if not terms:
        return True
    ring=terms[0].parent().ring()
    common=lcm([c.denominator() for c in terms])
    return not sum((c.numerator()*(common//c.denominator()) for c in terms),ring.zero())
