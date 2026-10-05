#!/usr/bin/env python3
"""Small exact transcription checks for manual M82--M89.

This is not an annihilation test, a Jones-color computation, or a proof
certificate. The arbitrary-index proofs are in manual_verification8_11.md.
Only standard-library Fractions and small source/endpoint identities are used.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import prod
import json


def sign(n):
    return -1 if n % 2 else 1


def check(v):
    q = v ** -2

    def qi(n):
        return (v**n - v ** -n) / (v - 1 / v)

    @lru_cache(None)
    def fac(n):
        assert n >= 0
        return prod((qi(j) for j in range(1, n + 1)), start=F(1))

    def leaf(t, k, eps):
        return sum((sign(j) * v ** (3 * eps * j * (j + 1)) * qi(2*j+1)
                    * fac(j+k) / fac(j-k) for j in range(k, t+1)), F(0))

    def endpoint(t, k, eps=1):
        return (sign(t+1) * v ** (3*eps*(t+1)**2 + eps*(1-k))
                * fac(t+k+1) / fac(t-k))

    def scale(t):
        return sign(t) * v ** (-3*t*(t+2)) / qi(t+1)

    def edge(t, k):
        return sign(k)*fac(t-k)/(fac(k)**2*fac(t+k+1))

    def kernel(t, k, h, m):
        return (sign(k+h)*fac(t-k)*fac(t-h)*fac(k+h)
                / (fac(k)*fac(h)*fac(t+k+1)*fac(t+h+1)
                   *fac(m-k)*fac(m-h)*fac(k+h-m)*fac(m)))

    @lru_cache(None)
    def phi(t, r, L, eps=1):
        N = q**t
        ans = F(0)
        for u in range(1, r+1):
            if eps == 1:
                c = sign(u-1)*q**((4-3*u*u-5*u)//2)*N**(1-3*u)
            else:
                c = sign(u-1)*q**((3*u*u+u-4)//2)*N**(3*u-2)*L
            ans += (c*(1-q**(2*u+1)*N*N)
                    *prod((1-q**j*N*L for j in range(2, u+1)), start=F(1))
                    /prod((L-q**p*N for p in range(1, u+1)), start=F(1)))
        return ans

    @lru_cache(None)
    def initial_residue(t, r, p):
        N = q**t
        P = q**p*N
        return sum((sign(u-1)*q**((4-3*u*u-5*u)//2)*N**(1-3*u)
                    *(1-q**(2*u+1)*N*N)
                    *prod((1-q**j*N*P for j in range(2,u+1)), start=F(1))
                    /prod((P-q**j*N for j in range(1,u+1) if j != p), start=F(1))
                    for u in range(p,r+1)), F(0))

    counts = dict(color_readouts=0, scalar_color_ratios=0,
                  untwisted_products=0, closed_middle_moments=0,
                  pole_rational_identities=0, pole_finite_sums=0)
    for t in range(3):
        N = q**t
        for k in range(t+1):
            K = q**k
            for eps in (-1, 1):
                for r in range(1,14):
                    assert leaf(t+r,k,eps)-leaf(t,k,eps) == phi(t,r,K,eps)*endpoint(t,k,eps)
                    counts['color_readouts'] += 1
            for h in range(t+1):
                H = q**h
                lo, hi = max(k,h), min(k+h,t)
                for r in range(14):
                    rho = (sign(r)*q**(3*r*(r+3)//2)*N**(3*r)
                           *(1-q*N)/(1-q**(r+1)*N)
                           *prod(((K-q**p*N)*(H-q**p*N) for p in range(1,r+1)), start=F(1))
                           /prod(((1-q**p*N*K)*(1-q**p*N*H) for p in range(2,r+2)), start=F(1)))
                    assert rho == scale(t+r)*edge(t+r,k)*edge(t+r,h)/(scale(t)*edge(t,k)*edge(t,h))
                    counts['scalar_color_ratios'] += 1
                untwisted = sum((qi(2*j+1)*fac(j+k)*fac(j+h)/(fac(j-k)*fac(j-h))
                                 for j in range(lo,t+1)), F(0))
                assert untwisted == fac(t+k+1)*fac(t+h+1)/(fac(t-k)*fac(t-h)*qi(k+h+1))
                counts['untwisted_products'] += 1

                def lam(M):
                    return (q*M*M/(N*K*H)*(1-K*H/M)*(1-q*q*N*M)*(1-N/M)
                            /((1-q*M)*(1-q*M/K)*(1-q*M/H)))

                def chi(M):
                    return (1/q-K*H)*(1-q*N)**2/(N*(1-q*M))

                def psi(M):
                    return (q-1)*M-(1/(q*N)+q*(K*H+N)-1-K-H)

                vals = {m: kernel(t,k,h,m)*endpoint(t,m) for m in range(lo,hi+1)}
                closed = sign(k+h+1)*v**(6-k-h)*(1-q)**2/(fac(k)**2*fac(h)**2)
                assert scale(t)*sum((chi(q**m)*x for m,x in vals.items()),F(0)) == closed
                counts['closed_middle_moments'] += 1
                for r in range(1,14):
                    residues = [F(0)]+[initial_residue(t,r,p) for p in range(1,r+1)]
                    for p in range(r,1,-1):
                        residues[p-1] += lam(q**(p-1)*N)*residues[p]/q
                    S = sum((residues[p]/((q**p*N-K)*(q**p*N-H)) for p in range(1,r+1)),F(0))
                    zeta = sum((residues[p]*q**p*N/((1-q**p*N)*(q**p*N-K)*(q**p*N-H))
                                for p in range(1,r+1)),F(0))

                    def delta_p(p, M):
                        P, rp = q**p*N, residues[p]
                        D = (P-K)*(P-H)
                        cur = rp*(M-K)*(M-H)/((M-P)*D)
                        if p == 1:
                            shifted = -rp*(M-K*H)*(1-q*q*N*M)/(N*(1-q*M)*D)
                        else:
                            shifted = -rp*q*(M-K*H)*(1-q*q*N*M)*(M-N)/(N*(1-q*M)*(q*M-P)*D)
                        return cur+shifted

                    for M in (F(7,11), F(11,7)):
                        assert phi(t,r,M) == (zeta*chi(M)+S*(psi(M)+chi(M))
                                               +sum((delta_p(p,M) for p in range(1,r+1)),F(0)))
                        counts['pole_rational_identities'] += 1
                    boundary = F(0)
                    if k+h >= t:
                        boundary = -residues[1]*(N-K*H)*(1+q*N)/(N*(q*N-K)*(q*N-H))*vals[t]
                    assert sum((phi(t,r,q**m)*x for m,x in vals.items()),F(0)) == (
                        zeta*sum((chi(q**m)*x for m,x in vals.items()),F(0))+boundary)
                    counts['pole_finite_sums'] += 1
    return counts


def coupled_check(v):
    q, delta = v**-2, v-1/v
    beta = v+1/v

    def qi(n):
        return (v**n-v**-n)/delta

    @lru_cache(None)
    def fac(n):
        assert n >= 0
        return prod((qi(j) for j in range(1,n+1)), start=F(1))

    def rf(n):
        return 1/fac(n) if n >= 0 else F(0)

    def eig(k):
        return qi(k)*qi(k+1)

    def term(k,h,j):
        return sign(j)*v**(3*j*(j+1))*qi(2*j+1)*fac(j+k)*fac(j+h)*rf(j-k)*rf(j-h)

    def primitive(k,h,j):
        return sign(j)*v**(3*j*j)*qi(j)*fac(j+k)*fac(j+h)*rf(j-k-1)*rf(j-h-1)

    def polynomial(k,h,X):
        U = delta*delta*X+beta
        return v*v*(U*U-1)-v*(1+q**k+q**h)*U+q**k+q**h+q**(k+h)

    @lru_cache(None)
    def channel(t,k,h):
        return sum((term(k,h,j) for j in range(t+1)), F(0))

    def vector(t,k,h):
        return (channel(t,k,h),channel(t,k+1,h),primitive(k,h,t+1))

    def gauged(t,k,h):
        z0,z1,z2 = vector(t,k,h)
        a = v*delta*delta
        c = -delta*delta*v**(-k-h-1)
        return (a**(k+h)*z0,a**(k+h+1)*z1,a**(k+h)*c*z2)

    counts = dict(coupled_primitive_summands=0, coupled_transport_coordinates=0,
                  coupled_q_gauge_coordinates=0)
    for k in range(5):
        for h in range(5):
            for j in range(6):
                assert primitive(k,h,j+1)-primitive(k,h,j) == (
                    -v**(k+h+1)/delta**2*term(k,h,j)*polynomial(k,h,eig(j)))
                counts['coupled_primitive_summands'] += 1
    for t in range(4):
        for k in range(t+2):
            for h in range(t+2):
                a2 = v*v*delta**4
                a1 = delta*delta*(2*v*v*beta-v*(1+q**k+q**h))
                a0 = polynomial(k,h,F(0))
                D0 = a2*eig(k)**2+a1*eig(k)+a0
                D1 = a2*(eig(k)+eig(k+1))+a1
                c = -delta*delta*v**(-k-h-1)
                z0,z1,z2 = vector(t,k,h)
                next_z = (-D0*z0-D1*z1+c*z2)/a2
                assert vector(t,k+1,h) == (z1,next_z,qi(t+k+2)*qi(t-k)*z2)
                assert vector(t,k,h+1) == ((eig(k)-eig(h))*z0+z1,
                    next_z+(eig(k+1)-eig(h))*z1,qi(t+h+2)*qi(t-h)*z2)
                counts['coupled_transport_coordinates'] += 6
                N,K,H = q**t,q**k,q**h
                d = (1-q*K)*(1-q*K*H)/(q*q*K*K)
                b = (1/q+1/q**2)/K+q*K-1-H
                eta = (1/K-1/H)/q+K-H
                e = 1-1/(q*K)-1/(q*H)
                T = lambda L: (1-q*q*N*L)*(1-N/L)/(q*N)
                g0,g1,g2 = gauged(t,k,h)
                assert gauged(t,k+1,h) == (g1,-d*g0-b*g1+g2,T(K)*g2)
                assert gauged(t,k,h+1) == (eta*g0+g1,-d*g0+e*g1+g2,T(H)*g2)
                counts['coupled_q_gauge_coordinates'] += 6
    return counts


if __name__ == '__main__':
    totals = {}
    for value in (F(2), F(3,2)):
        for name, count in (check(value) | coupled_check(value)).items():
            totals[name] = totals.get(name, 0)+count
    print(json.dumps(dict(status='exact_small_source_transcriptions_passed',
                         counts=totals, raw_operator_evaluated=False,
                         jones_colors_computed=False, annihilation_proved=False), indent=2))
