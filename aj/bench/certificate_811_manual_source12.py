#!/usr/bin/env python3
"""Exact compact source matrices and boundary moments from manual M95--M100.

The matrix generators use only field arithmetic, so they can also be used
over a characteristic-zero rational function field. The current executable
audit uses small Fractions and actual channel definitions, never the stored
operator or a Jones-color evaluation. The source laws are proved by hand in
manual_verification8_11.md; no annihilation certificate is asserted here.
Any large symbolic use must run through aj/memory_guard.py.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import prod
import json


def tensor(*matrices):
    out = [[1]]
    for b in matrices:
        out = [[out[i][j]*b[k][l] for j in range(len(out[0])) for l in range(len(b[0]))]
               for i in range(len(out)) for k in range(len(b))]
    return out


def scale_matrix(c, matrix):
    return [[c*x for x in row] for row in matrix]


def matrix_product(a, b):
    return [[sum((a[i][k]*b[k][j] for k in range(len(b)) if a[i][k] and b[k][j]),0)
             for j in range(len(b[0]))] for i in range(len(a))]


def act(matrix, vector):
    return [sum((a*b for a,b in zip(row,vector)),0) for row in matrix]


def coupled_label(q,N,K,H,axis):
    d = (1-q*K)*(1-q*K*H)/(q*q*K*K)
    T = lambda L: (1-q*q*N*L)*(1-N/L)/(q*N)
    if axis == 'k':
        b = (1/q+1/q**2)/K+q*K-1-H
        return [[0,1,0],[-d,-b,1],[0,0,T(K)]]
    if axis == 'h':
        eta = (1/K-1/H)/q+K-H
        e = 1-1/(q*K)-1/(q*H)
        return [[eta,1,0],[-d,e,1],[0,0,T(H)]]
    raise ValueError('axis must be k or h')


def coupled_color(q,N,K,H):
    g0 = -(1-q**3*N*N)/(q*q*N*K*H*(1-q*N)*(1-q*N/K)*(1-q*N/H))
    g1 = -(1-q**3*N*N)*(1-q*q*N*K)/(q**4*N*N*K*H*(1-q*N)*(1-q*N/H))
    d0 = -(1-q*q*N)*(1-q*q*N*K)*(1-q*q*N*H)/(q**6*N**3*K*H*(1-q*N)*(1-q*N/K)*(1-q*N/H))
    return [[1,0,g0],[0,1,g1],[0,0,d0]]


def source_label(q,N,K,H,axis):
    """Interior chart: k<s for axis k, h<s for axis h at index units."""
    I = [[1,0],[0,1]]
    if axis == 'k':
        P = [[-1/K,-q*q],[0,(1-q*q*N*K)*(1-N/K)/N]]
        c = -q*q*N*K/((1-N/K)*(1-q*K)**2*(1-q*q*N*K))
        return scale_matrix(c,tensor(P,coupled_label(q,N,K,H,'k'),I))
    if axis == 'h':
        P = [[-q*q*H,-1],[0,(1-q*q*N*H)*(1-N/H)/N]]
        c = -q*N*H/((1-N/H)*(1-q*H)**2*(1-q*q*N*H))
        return scale_matrix(c,tensor(I,coupled_label(q,N,K,H,'h'),P))
    raise ValueError('axis must be k or h')


def source_color(q,N,K,H):
    """Old square color chart; new-label births are separate in M97."""
    Cp = [[1,q**-2*N**-2*(1-q**3*N*N)/(K-q*N)],
          [0,-q**-5*N**-3*(1-q*q*N*K)/(K-q*N)]]
    Cm = [[1,N*H*(1-q**3*N*N)/(H-q*N)],
          [0,-q**4*N**3*(1-q*q*N*H)/(H-q*N)]]
    rho = -q**6*N**3*(K-q*N)*(H-q*N)*(1-q*N)/((1-q*q*N)*(1-q*q*N*K)*(1-q*q*N*H))
    return scale_matrix(rho,tensor(Cp,coupled_color(q,N,K,H),Cm))


def target_row(q,N,K,H,coefficients):
    """Exact sum b_r e_000 Color_r; does not assert it is a zero row."""
    current = [[int(i==j) for j in range(12)] for i in range(12)]
    target = [0]*12
    for r,b in enumerate(coefficients):
        if r:
            current = matrix_product(source_color(q,q**(r-1)*N,K,H),current)
        target = [x+b*y for x,y in zip(target,current[0])]
    return target


def audit(v):
    q,delta = v**-2,v-1/v
    power = v*delta*delta
    sg = lambda n: -1 if n % 2 else 1

    def qi(n):
        return (v**n-v**-n)/delta

    @lru_cache(None)
    def fac(n):
        assert n >= 0
        return prod((qi(j) for j in range(1,n+1)),start=F(1))

    def rf(n):
        return 1/fac(n) if n >= 0 else F(0)

    @lru_cache(None)
    def leaf(s,k,eps):
        return sum((sg(j)*v**(3*eps*j*(j+1))*qi(2*j+1)*fac(j+k)*rf(j-k)
                    for j in range(s+1)),F(0))

    def endpoint(s,k,eps):
        return sg(s+1)*v**(3*eps*(s+1)**2+eps*(1-k))*fac(s+k+1)*rf(s-k)

    @lru_cache(None)
    def middle(s,k,h):
        return sum((sg(j)*v**(3*j*(j+1))*qi(2*j+1)*fac(j+k)*fac(j+h)*rf(j-k)*rf(j-h)
                    for j in range(s+1)),F(0))

    def theta(s,k,h):
        return sg(s+1)*v**(3*(s+1)**2)*qi(s+1)*fac(s+k+1)*fac(s+h+1)*rf(s-k)*rf(s-h)

    def coupled(s,k,h):
        c = -delta*delta*v**(-k-h-1)
        return [power**(k+h)*middle(s,k,h),power**(k+h+1)*middle(s,k+1,h),
                power**(k+h)*c*theta(s,k,h)]

    def framing(s):
        return sg(s)*v**(-3*s*(s+2))/qi(s+1)

    def edge(s,k):
        return sg(k)*fac(s-k)/(fac(k)**2*fac(s+k+1))

    @lru_cache(None)
    def source(s,k,h):
        cp,cm = [leaf(s,k,1),endpoint(s,k,1)],[leaf(s,h,-1),endpoint(s,h,-1)]
        z = coupled(s,k,h)
        w = framing(s)*edge(s,k)*edge(s,h)*power**(-k-h)
        return [w*a*b*c for a in cp for b in z for c in cm]

    counts = dict(coupled_color_coordinates=0, source_label_coordinates=0,
                  source_color_coordinates=0, source_endpoint_bindings=0,
                  facet_terms=0, corner_values=0, birth_gaussian_transforms=0,
                  thirteen_shift_readouts=0, birth_flux_coordinates=0,
                  birth_recursions=0, birth_unfoldings=0, pure_q_birth_values=0,
                  terminating_parameter_sums=0, endpoint_scalar_moments=0,
                  endpoint_double_moments=0)
    for s in range(3):
        N = q**s
        for k in range(s+1):
            K = q**k
            for h in range(s+1):
                H = q**h
                assert act(coupled_color(q,N,K,H),coupled(s,k,h)) == coupled(s+1,k,h)
                counts['coupled_color_coordinates'] += 3
                actual = source(s,k,h)
                assert act(source_color(q,N,K,H),actual) == source(s+1,k,h)
                counts['source_color_coordinates'] += 12
                for axis in ('k','h'):
                    if (k if axis == 'k' else h) < s:
                        nxt = source(s,k+1,h) if axis == 'k' else source(s,k,h+1)
                        assert act(source_label(q,N,K,H,axis),actual) == nxt
                        counts['source_label_coordinates'] += 12
                c = sg(k+h)*v**(4-k-h)*(1-q)**2/(fac(k)**2*fac(h)**2)
                for alpha in range(2):
                    for beta in range(2):
                        up = leaf(s,k,1) if alpha == 0 else endpoint(s,k,1)
                        um = leaf(s,h,-1) if beta == 0 else endpoint(s,h,-1)
                        assert actual[(alpha*3+2)*2+beta] == c*up*um
                        counts['source_endpoint_bindings'] += 1
    for n in range(1,5):
        pm = v**(3*n*n)*fac(2*n+1)/(qi(n+1)*fac(n)**2)
        pp = v**(-3*n*(n+2))*fac(2*n+1)/(qi(n+1)*fac(n)**2)
        for k in range(n+1):
            assert source(n,n,k)[0] == pm*sg(k)*leaf(n,k,-1)/(fac(k)**2*qi(n+k+1))
            assert source(n,k,n)[0] == pp*sg(k)*leaf(n,k,1)/(fac(k)**2*qi(n+k+1))
            counts['facet_terms'] += 2
        corner = v**(-3*n)*fac(2*n+1)*fac(2*n)/(qi(n+1)*fac(n)**4)
        assert source(n,n,n)[0] == corner
        counts['corner_values'] += 1
        for eps in (-1,1):
            left = sum((sg(k)*leaf(n,k,eps)/(fac(k)**2*qi(n+k+1)) for k in range(n+1)),F(0))
            right = fac(n)**2*sum((v**(3*eps*j*(j+1))*qi(2*j+1)/(fac(n-j)*fac(n+j+1))
                                     for j in range(n+1)),F(0))
            assert left == right
            counts['birth_gaussian_transforms'] += 1
    s,k,h = 2,0,1
    coeffs = [F((-1 if r % 2 else 1)*(r+1),r+2) for r in range(14)]
    coeffs[-1] = F(1)
    row = target_row(q,q**s,q**k,q**h,coeffs)
    assert all(row[(alpha*3+1)*2+beta] == 0 for alpha in range(2) for beta in range(2))
    assert sum((a*b for a,b in zip(row,source(s,k,h))),F(0)) == (
        sum((b*source(s+r,k,h)[0] for r,b in enumerate(coeffs)),F(0)))
    counts['thirteen_shift_readouts'] += 1
    def poch(m):
        ans = F(1)
        for i in range(1,m+1):
            ans *= 1-q**i
        return ans

    def tau(n,j):
        if j < 0 or j > n:
            return F(0)
        return poch(n)**2*q**(-j*(j+2))/(poch(n-j)*poch(n+j+1))

    def wp(n):
        return sum(((1-q**(2*j+1))*tau(n,j) for j in range(n+1)),F(0))

    def wm(n):
        return v**(-n)*fac(n)**2*sum((v**(-3*j*(j+1))*qi(2*j+1)
                   /(fac(n-j)*fac(n+j+1)) for j in range(n+1)),F(0))

    for n in range(6):
        A = q**(n+1)
        def flux(j):
            J = q**j
            return q*J**2*(1-q*A*J)*tau(n+1,j)
        for j in range(n+2):
            assert flux(j+1)-flux(j) == (1-q**(2*j+1))*(
                (1-A)**2*tau(n,j)-q*A**2*tau(n+1,j))
            counts['birth_flux_coordinates'] += 1
        assert flux(0) == q and flux(n+2) == 0
        assert (1-A)**2*wp(n)-q**(2*n+3)*wp(n+1) == -q
        assert wm(n+1) == q*(1-A)**2*wm(n)+q**(2*n+2)
        counts['birth_recursions'] += 2
        assert wp(n) == q**(-n*(n+2))*poch(n)**2*sum(
            (q**(k*k)/poch(k)**2 for k in range(n+1)),F(0))
        assert wm(n) == q**n*poch(n)**2*sum(
            (q**k/poch(k)**2 for k in range(n+1)),F(0))
        counts['birth_unfoldings'] += 2
        an = sum((q**k/poch(k)**2 for k in range(n+1)),F(0))
        bn = sum((q**(k*k)/poch(k)**2 for k in range(n+1)),F(0))
        pure_birth = poch(2*n+1)/(1-q**(n+1))*(
            q**(-2*n*n)*an+q**n*bn-q**(-n*n+n)*poch(2*n)/poch(n)**4)
        physical_birth = (sum((source(n,n,k)[0]+source(n,k,n)[0]
                          for k in range(n+1)),F(0))-source(n,n,n)[0])
        assert pure_birth == physical_birth
        counts['pure_q_birth_values'] += 1
    def pprod(a,k):
        return prod((1-a*q**i for i in range(k)),start=F(1))

    for s in range(6):
        for a,c in ((F(2),q),(F(3),q*q),(q**(s+2),q)):
            left = sum((pprod(q**(-s),k)*pprod(a,k)*q**k/
                       (poch(k)*pprod(c,k)) for k in range(s+1)),F(0))
            right = prod((a-c*q**j for j in range(s)),start=F(1))/pprod(c,s)
            assert left == right
            counts['terminating_parameter_sums'] += 1
        def fs(z):
            return sum((pprod(q**(-s),k)*pprod(q**(s+2),k)*z**k/poch(k)**2
                        for k in range(s+1)),F(0))
        assert fs(q) == sg(s)*q**(s*(s+1)//2)*(1-q**(s+1))/(1-q)
        assert fs(1/q) == sg(s)*q**(-s*(s+3)//2)*(1-q**(s+1))/(1-q)
        assert fs(F(1)) == sg(s)*q**(-s*(s+1)//2)*(1-q**((s+1)**2))/(1-q**(s+1))
        counts['endpoint_scalar_moments'] += 3
        direct = sum((source(s,k,h)[11] for k in range(s+1) for h in range(s+1)),F(0))
        assert direct == q**(-s-2)*(1-q**(s+1))**2*(1-q**((s+1)**2))/(1-q)
        counts['endpoint_double_moments'] += 1
    return counts


if __name__ == '__main__':
    counts = {}
    for v in (F(2),F(3,2)):
        for name,count in audit(v).items():
            counts[name] = counts.get(name,0)+count
    print(json.dumps(dict(status='exact_compact_source_transcriptions_passed',counts=counts,
                         raw_operator_evaluated=False,jones_colors_computed=False,
                         annihilation_proved=False),indent=2))
