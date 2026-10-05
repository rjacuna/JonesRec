#!/usr/bin/env python3
"""Small exact audit of manual M90--M93, using synthetic non-solutions.

No stored knot operator or Jones value is evaluated. Explicit paths, a
companion matrix product, and a denominator-free DAG are checked against
the recursive definition. The source S is deliberately not assumed to
satisfy the recurrence, so the forced-error identity is checked nontrivially.
"""
from fractions import Fraction
from functools import lru_cache
from math import prod
import json


def audit(order):
    def a(r, s):
        if r == order:
            return s+2
        return (-1 if r % 2 else 1)*(r+1)*(s+1)+r-2*s

    def source(n):
        return Fraction((n+1)**2+2*n)

    def weight(n, child):
        return -Fraction(a(child-(n-order), n-order), a(order, n-order))

    @lru_cache(None)
    def paths(n, terminal):
        if n == terminal:
            return ((n,),)
        if n < order or n < terminal:
            return ()
        return tuple((n,)+tail for child in range(max(0,n-order),n)
                     for tail in paths(child,terminal))

    @lru_cache(None)
    def seed_paths(n):
        if n < order:
            return ((n,),)
        return tuple((n,)+tail for child in range(n-order,n)
                     for tail in seed_paths(child))

    def path_weight(path):
        return prod((weight(x,y) for x,y in zip(path,path[1:])), start=Fraction(1))

    def clearing(n):
        return prod((a(order,s) for s in range(n-order+1)), start=1)

    count = order+6
    h, cleared, delta = [], [], [Fraction(0)]*count
    counts = dict(path_unfoldings=0, cleared_path_unfoldings=0,
                  cleared_dag_values=0, global_error_unfoldings=0,
                  companion_coordinates=0, nonzero_local_errors=0)
    for n in range(count):
        if n < order:
            h.append(source(n))
            cleared.append(source(n))
        else:
            h.append(sum((weight(n,j)*h[j] for j in range(n-order,n)), Fraction(0)))
            s = n-order
            cleared.append(-sum((a(j-s,s)*(clearing(n-1)//clearing(j))*cleared[j]
                                 for j in range(s,n)), Fraction(0)))
            delta[n] = source(n)-sum((weight(n,j)*source(j) for j in range(s,n)), Fraction(0))
            counts['nonzero_local_errors'] += delta[n] != 0
        allpaths = seed_paths(n)
        assert h[n] == sum((path_weight(p)*source(p[-1]) for p in allpaths), Fraction(0))
        counts['path_unfoldings'] += 1
        rhs = Fraction(0)
        for path in allpaths:
            used = {parent-order for parent in path[:-1]}
            coeff = prod((-a(child-(parent-order),parent-order)
                          for parent,child in zip(path,path[1:])), start=1)
            coeff *= prod((a(order,s) for s in range(n-order+1) if s not in used), start=1)
            rhs += coeff*source(path[-1])
        assert rhs == clearing(n)*h[n] == cleared[n]
        counts['cleared_path_unfoldings'] += 1
        counts['cleared_dag_values'] += 1
        error = sum((sum((path_weight(p) for p in paths(n,m)),Fraction(0))*delta[m]
                     for m in range(order,n+1)),Fraction(0))
        assert source(n)-h[n] == error
        counts['global_error_unfoldings'] += 1

    def matmul(left, right):
        return [[sum((left[i][k]*right[k][j] for k in range(order)),Fraction(0))
                 for j in range(order)] for i in range(order)]

    phi = [[Fraction(i==j) for j in range(order)] for i in range(order)]
    for s in range(7):
        out = [sum((phi[i][j]*source(j) for j in range(order)),Fraction(0))
               for i in range(order)]
        assert out == h[s:s+order]
        counts['companion_coordinates'] += order
        C = [[Fraction(0)]*order for _ in range(order)]
        for i in range(order-1):
            C[i][i+1] = Fraction(1)
        C[-1] = [-Fraction(a(r,s),a(order,s)) for r in range(order)]
        phi = matmul(C, phi)
    return counts


if __name__ == '__main__':
    counts = {}
    for order in (1,2,3,13):
        for name,count in audit(order).items():
            counts[name] = counts.get(name,0)+count
    print(json.dumps(dict(status='exact_recursive_unfolding_transcriptions_passed',
                         counts=counts, synthetic_sources_only=True,
                         raw_operator_evaluated=False, jones_colors_computed=False,
                         annihilation_proved=False),indent=2))
