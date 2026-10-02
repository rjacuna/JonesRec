"""Exact discovery/replay for the missing 5_2 Racah-to-Newton source bridge.

The scalar flux identity is kernel-proved in QSeries/RacahNewtonCert.lean.
Finite checks here cover its regular certificate at both support endpoints
and compare the proposed expansion with the independently evaluated engine.
The all-color engine expansion is now proved in Engine/RacahNewtonExpansion.lean.
These replay checks do not prove actual Jones AnnAll.
"""
from functools import lru_cache
from math import prod
from pathlib import Path
import sys
from sage.all import QQ, PolynomialRing


def scalar_certificate():
    R = PolynomialRing(QQ, names=('q', 'C', 'E', 'N', 'V'))
    q, C, E, N, V = R.gens()
    rise = (1-q*C)*(N-C)*(1-q**2*N*C)/(N*(1-q*C**2)*(1+q*C))
    fall = (1-C)*(1-q*N*C)*(q*N-C)/(N*(1+C)*(1-q*C**2))
    eigen = (1-E)*(1-q*E)/E
    plus = (q*C-1)*(1-q*C*V)/((q*C-V)*(1-q*C))
    minus = (C-V)*(1-C)/((C-1)*(1-C*V))
    flux = (1-V)**2*(q*N-V)*(1-q*N*V)*C/(N*V*(q*C-V)*(1-C*V))
    shifted = (E-V)*(1-q*E*V)/(E*V)
    assert rise*(plus-1)+fall*(minus-1)-eigen == shifted-flux
    weight = (q*C-V)*(1-C*V)/((q*C-1)*(1-C))
    next_weight = (1-C*V)*(1-q*C*V)/((1-C)*(1-q*C))
    prev_weight = (q*C-V)*(C-V)/((q*C-1)*(C-1))
    regular_flux = (1-V)**2*(q*N-V)*(1-q*N*V)*C/(N*V*(q*C-1)*(1-C))
    assert (rise*next_weight+fall*prev_weight-(rise+fall+eigen)*weight ==
            weight*shifted-regular_flux)


def normalized_recurrence():
    """Compare with the already formalized Racah recurrence, symbolically.

    H=v^c, L=v^n, Y=v^e; q=v^-2. The normalization prefactor is
    h(c)=(-1)^c [n-c]! [c]!^2/[n+c+1]!. These checks concern coefficients;
    the coefficient and factorial-prefactor matches are now also proved in Lean.
    """
    R = PolynomialRing(QQ, names=('v', 'H', 'L', 'Y'))
    v, H, L, Y = R.gens()
    Q = lambda z: (z-1/z)/(v-1/v)
    q, C, N = v**(-2), H**(-2), L**(-2)
    rise = (1-q*C)*(N-C)*(1-q**2*N*C)/(N*(1-q*C**2)*(1+q*C))
    fall = (1-C)*(1-q*N*C)*(q*N-C)/(N*(1+C)*(1-q*C**2))
    alpha = (v-1/v)**2*Q(v*H)**4/(Q(v*H**2)*Q(v**2*H**2))
    gamma = ((v-1/v)**2*Q(v*L*H)**2*Q(v*L/H)**2/
             (Q(H**2)*Q(v*H**2)))
    beta = 2*(v*L+1/(v*L))**2/((H+1/H)*(v*H+1/(v*H)))
    # h(c)/h(c+1) and h(c)/h(c-1), respectively.
    next_prefactor = -Q(L/H)*Q(v**2*L*H)/Q(v*H)**2
    prev_prefactor = -Q(H)**2/(Q(v*L/H)*Q(v*L*H))
    assert rise == alpha*next_prefactor/v
    assert fall == gamma*prev_prefactor/v
    assert beta/v == 1+q-rise-fall
    E = Y**(-2)
    eigen = (1-E)*(1-q*E)/E
    assert eigen == (v*Y**2+1/(v*Y**2))/v-1-q
    rise0 = (N-1)*(1-q**2*N)/(N*(1+q))
    alpha0 = (v-1/v)**2/Q(v**2)
    beta0 = (v*L+1/(v*L))**2/(v+1/v)
    assert rise0 == -alpha0*Q(L)*Q(v**2*L)/v
    assert beta0/v == 1+q-rise0


def finite_certificate(q, max_color):
    @lru_cache(None)
    def poch(a, k):
        return prod((1-a*q**j for j in range(k)), start=q.parent()(1))

    def term(n, c, e, k):
        if not 0 <= c <= n or k > min(c, e):
            return q.parent()(0)
        return (q**k*poch(q**(-c), k)*poch(q**(c+1), k)*
                poch(q**(-e), k)*poch(q**(e+1), k)/
                (poch(q, k)**2*poch(q**(-n), k)*poch(q**(n+2), k)))

    def flux(n, c, e, k):
        if k == 0:
            return q.parent()(0)
        # Regular form: avoids the artificial 0/0 at k=c+1.
        return (poch(q**(-c), k-1)*poch(q**(c+1), k-1)*
                poch(q**(-e), k)*poch(q**(e+1), k)/
                (poch(q, k-1)**2*poch(q**(-n), k-1)*poch(q**(n+2), k-1)))

    checks = 0
    for n in range(max_color+1):
        N = q**n
        for c in range(n+1):
            C = q**c
            rise = (1-q*C)*(N-C)*(1-q**2*N*C)/(N*(1-q*C**2)*(1+q*C))
            fall = (1-C)*(1-q*N*C)*(q*N-C)/(N*(1+C)*(1-q*C**2))
            for e in range(n+1):
                E = q**e
                eigen = (1-E)*(1-q*E)/E
                assert flux(n, c, e, 0) == flux(n, c, e, n+1) == 0
                for k in range(n+1):
                    lhs = (rise*term(n, c+1, e, k)+fall*term(n, c-1, e, k)-
                           (rise+fall+eigen)*term(n, c, e, k))
                    assert lhs == flux(n, c, e, k+1)-flux(n, c, e, k), (n,c,e,k)
                    checks += 1
    return checks


def engine_comparison(max_color):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'skein'))
    import recoupling as engine
    q = engine.A**(-4)

    @lru_cache(None)
    def poch(a, k):
        return prod((1-a*q**j for j in range(k)), start=engine.R(1))

    checks = 0
    for n in range(max_color+1):
        for c in range(n+1):
            for e in range(n+1):
                actual = (engine.Delta(n)*engine.tet_kl(n,n,2*c,n,n,2*e)/
                          (engine.theta(n,n,2*c)*engine.theta(n,n,2*e)))
                proposed = sum((q**k*poch(q**(-c),k)*poch(q**(c+1),k)*
                                poch(q**(-e),k)*poch(q**(e+1),k)/
                                (poch(q,k)**2*poch(q**(-n),k)*poch(q**(n+2),k))
                                for k in range(min(c,e)+1)), engine.R(0))
                assert actual == proposed, (n,c,e)
                checks += 1
    return checks


if __name__ == '__main__':
    scalar_certificate()
    normalized_recurrence()
    print('Six exact symbolic engine/Newton recurrence coefficient comparisons', flush=True)
    count = finite_certificate(QQ(2), 8)
    count += finite_certificate(QQ(2)/3, 8)
    print(f'{count} exact regular-flux checks, including all support endpoints', flush=True)
    count = engine_comparison(3)
    print(f'{count} exact rational-function engine comparisons', flush=True)
    print('All-color engine expansion is kernel-proved; actual Jones AnnAll remains unproved.', flush=True)
