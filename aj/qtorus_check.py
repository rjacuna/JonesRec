"""Exact quantum-torus check: is an eliminated element E (dict (a,b)->coeff in Q(t), monomials M^a L^b, L M = t^2 M L)
a left multiple U*P or right multiple P*U of a target P, with U in a box of L-orders and M-powers?  Also compares with a
reference element up to a monomial factor.   sage -python qtorus_check.py ELEMENTS.log 'P as python dict' """
import sys, re
from sage.all import PolynomialRing, QQ, sage_eval, matrix, vector, FractionField
Rt = FractionField(PolynomialRing(QQ, 't')); t = Rt.gen()
def parse_elements(path):
    els = []
    for line in open(path):
        if line.startswith('ELEMENT:'):
            els.append({(int(m.group(2)), int(m.group(3))): Rt(sage_eval(m.group(1), locals={'t': t}))
                        for m in re.finditer(r'\(([^()]*(?:\([^()]*\)[^()]*)*)\)\*M\^(-?\d+)\*L\^(-?\d+)', line)})
    return els
def mul(A, B):
    out = {}
    for (a1, b1), c1 in A.items():
        for (a2, b2), c2 in B.items():
            k = (a1 + a2, b1 + b2); out[k] = out.get(k, 0) + c1 * c2 * t ** (2 * b1 * a2)
    return {k: v for k, v in out.items() if v != 0}
def monomial_multiple(E, R):
    """E = c t^k M^a L^b * R ?  (left multiplication by a monomial)"""
    if set((a, b) for a, b in E) == set() or len(E) != len(R): return None
    (a0, b0) = min(E); (a1, b1) = min(R); da, db = a0 - a1, b0 - b1
    if set((a + da, b + db) for a, b in R) != set(E): return None
    ratios = {E[(a + da, b + db)] / (c * t ** (2 * db * a)) for (a, b), c in R.items()}
    return list(ratios)[0] if len(ratios) == 1 else None
def divide(E, P, side, orders, mrange):
    """solve E = U*P (side 'left') or E = P*U ('right') for U = sum u_{ab} M^a L^b, b in orders, a in mrange, over Q(t)."""
    basis = [(a, b) for b in orders for a in mrange]
    cols = []
    for (a, b) in basis:
        U = {(a, b): Rt(1)}; prod = mul(U, P) if side == 'left' else mul(P, U); cols.append(prod)
    keys = sorted(set(k for c in cols for k in c) | set(E))
    A = matrix(Rt, [[c.get(k, 0) for c in cols] for k in keys]); y = vector(Rt, [E.get(k, 0) for k in keys])
    try: sol = A.solve_right(y)
    except ValueError: return None
    return {basis[i]: sol[i] for i in range(len(basis)) if sol[i] != 0}
if __name__ == '__main__':
    els = parse_elements(sys.argv[1]); P = eval(sys.argv[2]); P = {k: Rt(sage_eval(str(v), locals={'t': t})) for k, v in P.items()}
    ref = mul({(4, 0): t ** 11, (0, 1): Rt(1)}, {(6, 0): t ** 3, (0, 1): Rt(-1)})     # BJ (1.7): (t^11 M^4 + L)(t^3 M^6 - L)
    print("BJ (1.7) expanded:", ref)
    for i, E in enumerate(els):
        print("element %d: %d terms; monomial multiple of (1.7): %s" % (i, len(E), monomial_multiple(E, ref)))
        for side in ('left', 'right'):
            for orders in ([0, 1], [0, 1, 2], [-1, 0, 1], [-2, -1, 0, 1]):
                U = divide(E, P, side, orders, range(-20, 21))
                if U: print("   %s multiple of P with U orders %s: U = %s" % (side, orders, U)); break
