#!/usr/bin/env python3
"""Exact explicit colored Jones formula for knot 8_11 (requires SymPy).

jones_8_11(n) returns J_8_11(n) in q, for positive color n, with J(1)=1.
The Lean theorem is ChannelNetwork811.jones_vertex_source at index n-1.
Set s=n-1 and q=v**(-2). With quantum factorial [h]!, define
H(s,k)=(-1)**k [s-k]! / ([k]!**2 [s+k+1]!) and
Z_a(s,I)=sum_{j=max(I)}^s (-1)**(a*j) v**(a*j*(j+1)) [2*j+1]
         * product_{h in I} [j+h]!/[j-h]!.
Then J(n)=v**(-2*s*(s+2))/[s+1] times the sum over k,l,m=0..s of
H(s,k) H(s,l) H(s,m) Z_2(s,k) Z_-1(s,k,l) Z_2(s,l,m) Z_-3(s,m).

Computes directly in Q(v); no recurrence, stored Jones values or operator
coefficients are inputs. For example: python3 aj/jones_811.py 1 2 3.
Run large colors through an appropriate memory watchdog.
"""
import itertools
import operator
from functools import lru_cache

import sympy as sp
from sympy.polys.fields import field
from sympy.polys.domains import QQ

Kv, v = field("v", QQ)
q = sp.Symbol("q")


@lru_cache(maxsize=None)
def _jones_8_11(n):
    s = n - 1

    quantum_integer = {
        h: sum(
            (v**(h - 1 - 2*i) for i in range(h)),
            Kv.zero,
        )
        for h in range(1, 2*s + 2)
    }

    factorial = {0: Kv.one}
    for h in range(1, 2*s + 2):
        factorial[h] = factorial[h - 1] * quantum_integer[h]

    H = {
        k: (-1)**k * factorial[s - k]
        / (factorial[k]**2 * factorial[s + k + 1])
        for k in range(s + 1)
    }

    def Z(alpha, labels):
        total = Kv.zero

        for j in range(max(labels), s + 1):
            sign = -1 if (alpha*j) % 2 else 1
            term = (
                sign
                * v**(alpha*j*(j + 1))
                * quantum_integer[2*j + 1]
            )

            for h in labels:
                term *= factorial[j + h] / factorial[j - h]

            total += term

        return total

    indices = range(s + 1)
    pairs = list(itertools.product(indices, repeat=2))

    Z1 = {k: Z(2, (k,)) for k in indices}
    Z2 = {(k, l): Z(-1, (k, l)) for k, l in pairs}
    Z3 = {(k, l): Z(2, (k, l)) for k, l in pairs}
    Z4 = {m: Z(-3, (m,)) for m in indices}

    total = sum(
        (
            H[k] * H[l] * H[m]
            * Z1[k] * Z2[k, l] * Z3[l, m] * Z4[m]
            for k, l, m in itertools.product(indices, repeat=3)
        ),
        Kv.zero,
    )

    result_v = (
        v**(-2*s*(s + 2))
        * total
        / quantum_integer[s + 1]
    )

    denominator_terms = result_v.denom.terms()
    if len(denominator_terms) != 1:
        raise ValueError(
            f"At n={n}, the result has a non-monomial denominator in v."
        )

    (denominator_degree,), denominator_coefficient = denominator_terms[0]

    result_q = sp.Integer(0)
    for (exponent,), coefficient in result_v.numer.terms():
        v_exponent = exponent - denominator_degree

        if v_exponent % 2:
            raise ValueError(
                f"At n={n}, an odd power of v prevents conversion "
                "to an integer-power Laurent polynomial in q."
            )

        result_q += (
            sp.Rational(coefficient)
            / sp.Rational(denominator_coefficient)
            * q**(-(v_exponent // 2))
        )

    return sp.expand(result_q)


def jones_8_11(n):
    """Evaluate the supplied state sum at color n, using q = v**(-2)."""
    if isinstance(n, bool):
        raise TypeError("n must be a positive integer, not a boolean.")

    try:
        n = operator.index(n)
    except TypeError:
        raise TypeError("n must be a positive integer.") from None

    if n < 1:
        raise ValueError("n must be at least 1.")

    return _jones_8_11(n)

if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("colors", type=int, nargs="+", help="Positive representation dimensions")
    args = parser.parse_args()
    if any(n < 1 for n in args.colors):
        parser.error("colors must be positive integers")
    for n in args.colors:
        print(f"J_8_11({n}) = {jones_8_11(n)}", flush=True)
