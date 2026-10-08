"""Exact parabolic Riley polynomials, independent of the Jones/Ore search.

Run with Sage's Python.  Convention: w x = y w, x=[[1,1],[0,1]],
y=[[1,0],[-u,1]], w=x^e1 y^e2 ... y^e(p-1), e_i=(-1)^floor(i*q/p).
See Kitano--Morifuji, arXiv:1609.07819, section 1.  KnotInfo fractions with
even q are replaced by p-q, possibly choosing the mirror. The representative
is recorded; no oriented peripheral identification is inferred.

The output describes a parabolic slice over Q, never the number of complex
character curves, group epimorphisms, or the minimal order of a recurrence.
"""

import argparse
import json
from math import gcd
from pathlib import Path

from sage.all import QQ, ZZ, PolynomialRing, identity_matrix, matrix, prod


def odd_representative(p, q):
    """Choose an odd positive denominator, allowing the mirror representative."""
    ip, iq = int(p), int(q)
    if p != ip or q != iq:
        raise ValueError("Schubert coordinates must be integers")
    p, q = ip, iq
    if p <= 1 or p % 2 != 1 or not 0 < q < p or gcd(p, q) != 1:
        raise ValueError("require odd p > 1, 0 < q < p, and gcd(p,q)=1")
    return p, q if q % 2 else p - q


def schubert_word(p, q):
    p, q = odd_representative(p, q)
    return [(bool(i % 2), 1 if (i * q // p) % 2 == 0 else -1)
            for i in range(1, p)]


def word_matrix(p, q, ring=None):
    ring = PolynomialRing(ZZ, "u") if ring is None else ring
    u = ring.gen()
    result = identity_matrix(ring, 2)
    for upper, exponent in schubert_word(p, q):
        result *= (matrix(ring, [[1, exponent], [0, 1]]) if upper else
                   matrix(ring, [[1, 0], [-exponent * u, 1]]))
    return result


def riley_polynomial(p, q):
    return word_matrix(p, q)[0, 0]


def polynomial_record(p, q):
    """Factor over Q and check the full matrix identity and reconstruction."""
    original = [int(p), int(q)]
    p, q = odd_representative(p, q)
    W = word_matrix(p, q)
    ring = W.base_ring()
    u = ring.gen()
    f = W[0, 0]
    x = matrix(ring, [[1, 1], [0, 1]])
    y = matrix(ring, [[1, 0], [-u, 1]])
    if W.det() != 1 or W[1, 0] != -u * W[0, 1]:
        raise ArithmeticError("Riley word failed determinant or symmetry identity")
    if W * x - y * W != matrix(ring, [[0, f], [u * f, 0]]):
        raise ArithmeticError("Riley polynomial failed the full matrix relator")
    if f.degree() != (p - 1) // 2 or f[0] != 1 or abs(f.leading_coefficient()) != 1:
        raise ArithmeticError("Riley polynomial failed degree/normalization checks")
    factors = f.change_ring(QQ).factor()
    if factors.value() != f or any(not g.is_irreducible() for g, _ in factors):
        raise ArithmeticError("rational factorization failed verification")
    if f.gcd(f.derivative()).degree() != 0:
        raise ArithmeticError("Riley polynomial is not squarefree")
    return {
        "schubert_input": original,
        "schubert_odd": [p, q],
        "coefficients": [int(c) for c in f.list()],
        "degree": int(f.degree()),
        "unit": int(factors.unit()),
        "rational_factors": [
            {"coefficients": [int(c) for c in g.list()],
             "degree": int(g.degree()), "multiplicity": int(m)}
            for g, m in factors
        ],
        "trefoil_parameter_is_root": bool(f(1) == 0),
        "matrix_relator_checked": True,
        "squarefree_checked": True,
    }


def census():
    """All 2-bridge knots with 7--9 crossings and all 3-bridge 8-crossing knots."""
    from sage.knots.knotinfo import KnotInfo
    import importlib.metadata

    rows, three_bridge = [], []
    for crossings, count in [(7, 7), (8, 21), (9, 49)]:
        for index in range(1, count + 1):
            knot = getattr(KnotInfo, f"K{crossings}_{index}")
            bridge = int(knot[knot.items.bridge_index])
            fraction = knot[knot.items.two_bridge_notation]
            determinant = int(knot.determinant())
            if bridge == 2:
                if not fraction:
                    raise ValueError(f"missing 2-bridge fraction for {knot.name}")
                p, q = map(int, str(fraction).strip("[]").split(","))
                if p != determinant:
                    raise ArithmeticError(f"determinant mismatch for {knot.name}")
                row = polynomial_record(p, q)
                row.update(knot=knot.name[1:], crossings=crossings,
                           bridge_index=bridge, determinant=determinant)
                rows.append(row)
            elif crossings == 8 and bridge == 3:
                V = matrix(ZZ, knot.link().seifert_matrix())
                invariants = [abs(int(d)) for d in (V + V.transpose()).elementary_divisors()
                              if abs(d) != 1]
                if prod(invariants) != determinant or len(invariants) > 2:
                    raise ArithmeticError(f"branched homology mismatch for {knot.name}")
                three_bridge.append({
                    "knot": knot.name[1:], "bridge_index": bridge,
                    "determinant": determinant,
                    "branched_cover_h1_invariant_factors": invariants,
                    "seifert_matrix": [[int(v) for v in row] for row in V.rows()],
                })
    return {
        "schema": "jonesrec.riley-census.v1",
        "scope": "parabolic Riley factorization over Q; no character-component or Ore claims",
        "coefficient_order": "constant-first",
        "convention": "w*x=y*w; x=[[1,1],[0,1]]; y=[[1,0],[-u,1]]; e_i=(-1)^floor(i*q/p)",
        "knotinfo_version": importlib.metadata.version("database_knotinfo"),
        "sources": ["https://arxiv.org/abs/1609.07819", "https://knotinfo.math.indiana.edu/"],
        "two_bridge": rows,
        "three_bridge": three_bridge,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--pair", nargs=2, type=int, metavar=("P", "Q"))
    mode.add_argument("--census", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = census() if args.census else polynomial_record(*args.pair)
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
        print(f"Wrote {args.output}")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
