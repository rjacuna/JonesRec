#!/usr/bin/env python3
"""Exact compact source matrices and boundary moments from manual M95--M116.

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


def source_label_inverse_k(q,N,K,H):
    """Explicit inverse in M113; evaluate only where its divisors are units."""
    D = (1-q*q*N*K)*(1-N/K)
    T = D/(q*N)
    d = (1-q*K)*(1-q*K*H)/(q*q*K*K)
    b = (1/q+1/q**2)/K+q*K-1-H
    scalar = -q*q*N*K/(D*(1-q*K)**2)
    pinv = [[-K,-q*q*K*N/D],[0,N/D]]
    ainv = [[-b/d,-1/d,1/(d*T)],[1,0,0],[0,0,1/T]]
    return scale_matrix(1/scalar,tensor(pinv,ainv,[[1,0],[0,1]]))


def spectral_lambda(q,K):
    return 1/(q*K)+K-1-1/q


def spectral_source(vector,q,K):
    """M119: replace middle coordinate1 by its spectral-X moment."""
    out = list(vector)
    for alpha in range(2):
        for beta in range(2):
            out[(alpha*3+1)*2+beta] += spectral_lambda(q,K)*vector[(alpha*3)*2+beta]
    return out


def spectral_middle(q,N,K,H,axis):
    """Symmetric actual channel transport in the spectral-X frame."""
    L,R = (K,H) if axis == 'k' else (H,K)
    return [[-spectral_lambda(q,L),1,0],
            [-(L-1/q)*(R-1/q),R-1/q-1/(q*L),1],
            [0,0,(1-q*q*N*L)*(1-N/L)/(q*N)]]


def spectral_source_label(q,N,K,H,axis):
    I = [[1,0],[0,1]]
    if axis == 'k':
        P = [[-1/K,-q*q],[0,(1-q*q*N*K)*(1-N/K)/N]]
        c = -q*q*N*K/((1-N/K)*(1-q*K)**2*(1-q*q*N*K))
        return scale_matrix(c,tensor(P,spectral_middle(q,N,K,H,axis),I))
    P = [[-q*q*H,-1],[0,(1-q*q*N*H)*(1-N/H)/N]]
    c = -q*N*H/((1-N/H)*(1-q*H)**2*(1-q*q*N*H))
    return scale_matrix(c,tensor(I,spectral_middle(q,N,K,H,axis),P))


def spectral_source_label_k_regular(q,N,K,H):
    """M119: explicit k-chart regular at K=0; interior top still excluded."""
    J = (K-N)*(1-q*q*N*K)
    B = [[q*(1-K)*(1-q*K),-q*q*K,0],
         [K*(1-q*K)*(1-q*H),q*(1+K-q*K*H),-q*q*K],
         [0,0,q*(1-K/N)*(1-q*q*N*K)]]
    P = [[-N/J,-q*q*N*K/J],[0,1]]
    return scale_matrix(1/(1-q*K)**2,tensor(P,B,[[1,0],[0,1]]))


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


def target_row_scalar(q,N,K,H,coefficients):
    """Exact scalar factorization of the same target row, manual M107."""
    xp = xm = vmid = 0
    ap = am = rmid = 1
    target = [0]*12
    for r,b in enumerate(coefficients):
        if r:
            nt = q**(r-1)*N
            cp = q**-2*nt**-2*(1-q**3*nt*nt)/(K-q*nt)
            dp = -q**-5*nt**-3*(1-q*q*nt*K)/(K-q*nt)
            cm = nt*H*(1-q**3*nt*nt)/(H-q*nt)
            dm = -q**4*nt**3*(1-q*q*nt*H)/(H-q*nt)
            xp,ap = xp+cp*ap,dp*ap
            xm,am = xm+cm*am,dm*am
            rho = -q**6*nt**3*(K-q*nt)*(H-q*nt)*(1-q*nt)/(
                (1-q*q*nt)*(1-q*q*nt*K)*(1-q*q*nt*H))
            birth = q**4*nt*nt*(1-q**3*nt*nt)/(
                (1-q*q*nt)*(1-q*q*nt*K)*(1-q*q*nt*H))
            rmid,vmid = rho*rmid,rho*vmid+birth
        for alpha,up in enumerate((1,xp)):
            for beta,um in enumerate((1,xm)):
                target[(alpha*3)*2+beta] += b*rmid*up*um
                target[(alpha*3+2)*2+beta] += b*vmid*up*um
    return target


def endpoint_basis(q,N,i):
    """Coefficient list of V_i(K)=(q^2 N K;q)_i, manual M101."""
    out = [q**0]
    for j in range(i):
        a = q**(j+2)*N
        nxt = [0]*(len(out)+1)
        for k,c in enumerate(out):
            nxt[k] += c
            nxt[k+1] -= a*c
        out = nxt
    return out


def endpoint_polynomial_moment(q,N,coefficients,fsq,fs1,weighted=True):
    """Actual moment from supplied evaluated M100b/d scalar factors.

    weighted=True evaluates sum K U_s P(K); otherwise sum U_s P(K).
    No raw operator or annihilation claim is involved.
    """
    if not coefficients:
        return 0
    if not weighted:
        return coefficients[0]*fs1+endpoint_polynomial_moment(
            q,N,coefficients[1:],fsq,fs1,True)
    work = list(coefficients)
    ans = 0
    for i in range(len(work)-1,-1,-1):
        basis = endpoint_basis(q,N,i)
        c = work[i]/basis[-1]
        for j in range(i+1):
            work[j] -= c*basis[j]
        ratio = N**i
        for j in range(i):
            ratio *= (1-q**(j+2)*N)*(1-q**(-i-1+j)/N)/(1-q**(-i-1+j))
        ans += c*ratio
    return fsq*ans


def future_minus_difference(q,N,p,e):
    """Polynomial and simple-pole coefficients of D_e g_p, M102.

    Pole coefficient at p means coefficient of 1/(1-K/(q^p N)).
    This uses the canceled value at K=N when p=1.
    """
    assert p >= 1
    P = q**p*N
    if p == 1:
        return [e-2*P+P*P,P-e*q*q*N],{p:-(1-P)**2}
    R = P/q
    return [e*((1/N+q*q*N)*R-q*q*R*R)-2*P+P*P,
            P-e*q*q*R],{p:-(1-P)**2,p-1:e*(1-R/N)*(1-q*q*N*R)}


def reduce_future_minus(q,N,poles,polynomial=None,e=1):
    """Exact descending simple-pole reduction; retains the last flux.

    Input coefficients may belong to a rational function field. Return
    polynomial coefficient list and g_p flux coefficients. Summing the
    returned g_1 difference has the nonzero M102c upper contribution.
    Other returned g_p differences have zero upper contribution.
    """
    pending = dict(poles)
    out = list(polynomial or [0,0])
    if len(out) < 2:
        out += [0]*(2-len(out))
    fluxes = {}
    for p in range(max(pending,default=0),0,-1):
        r = pending.pop(p,0)
        if not r:
            continue
        poly,dpoles = future_minus_difference(q,N,p,e)
        c = r/dpoles[p]
        fluxes[p] = c
        for j,x in enumerate(poly):
            out[j] -= c*x
        if p > 1:
            pending[p-1] = pending.get(p-1,0)-c*dpoles[p-1]
    return out,fluxes


def future_plus_difference(q,N,p,e):
    """D_e h_(p-1) coefficients for p>=3, manual M103."""
    assert p >= 3
    a = q*q*N
    L = 1/(q**p*N)
    previous = q*L
    return [e*((1/N+a)*L-q*q*L*L)-2*previous+previous*previous,
            previous-e*q*q*L],{
                p:e*(1-L/N)*(1-a*L),p-1:-(1-previous)**2}


def reduce_future_plus(q,N,poles,polynomial=None,e=1):
    """Reduce to the actual remaining p=2 scalar moment, manual M103."""
    assert all(p >= 2 for p in poles)
    pending = dict(poles)
    out = list(polynomial or [0,0])
    if len(out) < 2:
        out += [0]*(2-len(out))
    fluxes = {}
    for p in range(max(pending,default=2),2,-1):
        r = pending.pop(p,0)
        if not r:
            continue
        poly,dpoles = future_plus_difference(q,N,p,e)
        c = r/dpoles[p]
        fluxes[p-1] = c
        for j,x in enumerate(poly):
            out[j] -= c*x
        pending[p-1] = pending.get(p-1,0)-c*dpoles[p-1]
    return out,pending.get(2,0),fluxes


def endpoint_residual_step(q,N,t):
    """Source-derived recursion for T_s=R_s/Z_s, manual M104f."""
    denom = (1-q**3*N*N)*(1-q**4*N*N)
    return (q**3*N*N*(1-q*N)*(1-q*q*N)*t+1+q*q*N-2*q**3*N*N)/denom


def endpoint_residual_product(q,s):
    """M131: product evaluation of the actual R_s left in M103/M104."""
    N=q**s
    poch=lambda n: prod((1-q**j for j in range(1,n+1)),start=q**0)
    P=poch(2*s+1)/poch(s)**2
    Z=(-1)**s*q**(-(s*(s+1)//2))
    return Z*(1/(1-q*N)-q**((s+1)**2)/((1+q*N)*P))


def vertex_polynomial_moment(q,J,coefficients,aj,bj,weighted=True):
    """M106: polynomial moment at the internal vertex, not color endpoint."""
    if not coefficients:
        return 0
    if not weighted:
        return coefficients[0]*bj+vertex_polynomial_moment(
            q,J,coefficients[1:],aj,bj,True)
    work = list(coefficients)
    ans = 0
    for i in range(len(work)-1,-1,-1):
        basis = endpoint_basis(q,J/q,i)
        c = work[i]/basis[-1]
        for j in range(i+1):
            work[j] -= c*basis[j]
        ratio = J**i
        for j in range(i):
            ratio *= (1-q**(j+1)*J)*(1-q**(-i+j)/J)/(1-q**(-i+j))
        ans += c*ratio
    return aj*ans


def reduce_gaussian_laurent(q,a,c,coefficients):
    """M109: exact Laurent flux reduction; returns residual and profile."""
    assert a != 0
    width = abs(2*a)
    work = {t:x for t,x in coefficients.items() if x}
    profile = {}
    def eliminate(degree,t):
        dc = q**(a+c+t)
        coefficient = work[degree]/(dc if degree == t+2*a else -1)
        profile[t] = profile.get(t,0)+coefficient
        for exponent,value in ((t+2*a,dc),(t,-1)):
            work[exponent] = work.get(exponent,0)-coefficient*value
            if not work[exponent]:
                work.pop(exponent)
    while work and max(work) >= width:
        degree = max(work)
        eliminate(degree,degree-2*a if a > 0 else degree)
    while work and min(work) < 0:
        degree = min(work)
        eliminate(degree,degree if a > 0 else degree-2*a)
    return work,profile


def endpoint_shift_axis_poles(q,N,r,t,chirality):
    """M114: partial fractions of v_(r,t)(K)*phi_(chirality,r)(K).

    All products have fixed length <=r. The expression is proper, so
    residues give its entire rational function, without a CAS expansion.
    """
    assert 0 <= t < r and chirality in ('plus','minus')
    minus,positive = {},{}
    for u in range(1,r+1):
        sign = -1 if (u-1) % 2 else 1
        if chirality == 'plus':
            scalar = sign*q**((4-3*u*u-5*u)//2)*N**(1-3*u)
        else:
            scalar = sign*q**((3*u*u+u-4)//2)*N**(3*u-2)
        scalar *= 1-q**(2*u+1)*N*N
        def numerator(K):
            return prod((K-q**p*N for p in range(t+2,r+1)),start=1)*prod(
                (1-q**p*N*K for p in range(2,u+1)),start=1)*(K if chirality == 'minus' else 1)
        for p in range(1,u+1):
            P = q**p*N
            denom = -P*prod((P-q**j*N for j in range(1,u+1) if j != p),start=1)*prod(
                (1-q**j*N*P for j in range(t+2,r+2)),start=1)
            minus[p] = minus.get(p,0)+scalar*numerator(P)/denom
        for p in range(t+2,r+2):
            L = 1/(q**p*N)
            denom = prod((L-q**j*N for j in range(1,u+1)),start=1)*prod(
                (1-q**j*N*L for j in range(t+2,r+2) if j != p),start=1)
            positive[p] = positive.get(p,0)+scalar*numerator(L)/denom
    return {p:x for p,x in minus.items() if x},{p:x for p,x in positive.items() if x}


def endpoint_rational_moment(q,N,minus,positive,fsq,fs1,rs,upper,weighted):
    e = q if weighted else 1
    polynomial,minus_fluxes = reduce_future_minus(q,N,minus,e=e)
    polynomial,remaining,_ = reduce_future_plus(q,N,positive,polynomial,e)
    result = endpoint_polynomial_moment(q,N,polynomial,fsq,fs1,weighted)
    result += remaining*((rs-fs1)/(q*q*N) if weighted else rs)
    result += minus_fluxes.get(1,0)*upper
    return result


def endpoint_direct_coordinate(q,N,coefficients,fsq,fs1,rs,upper_minus):
    """Entire G_(1,2,1) target contribution, M114, with exact boundaries.

    Input scalar states are the independently evaluated actual U_s sums
    M100/M104 and the M102 upper value. This does not check other target
    coordinates or assert annihilation.
    """
    result = 0
    for r,b in enumerate(coefficients):
        if not r or not b:
            continue
        for t in range(r):
            nt = q**t*N
            color = q**4*nt*nt*(1-q**3*nt*nt)/(1-q*q*nt)
            for i in range(t+1,r):
                ni = q**i*N
                color *= -q**6*ni**3*(1-q*ni)/(1-q*q*ni)
            mp,pp = endpoint_shift_axis_poles(q,N,r,t,'plus')
            mm,pm = endpoint_shift_axis_poles(q,N,r,t,'minus')
            plus = endpoint_rational_moment(q,N,mp,pp,fsq,fs1,rs,q*N*upper_minus,True)
            minus = endpoint_rational_moment(q,N,mm,pm,fsq,fs1,rs,upper_minus,False)
            result += b*color*plus*minus
    return q**-2/N*(1-q*N)**2*result


def compress_supported_top_k(q,N,H,row):
    """M116: supported top ledger against the two ACTUAL edge coordinates."""
    a = q*q*N
    ct = q*q*N*N/((1-q*N)*(1-q*N*H))
    return [-a*ct*row[beta]-a*row[4+beta]+ct*row[6+beta]+row[10+beta]
            for beta in range(2)]


def compress_supported_top_h(q,N,K,row):
    a = q*q*N
    middle = (q*q*N*N/((1-q*N)*(1-q*N*K)),q*N*(1-N/K)/(1-q*N),1)
    return [sum((mi*(-row[(alpha*3+i)*2]/a+row[(alpha*3+i)*2+1])
                 for i,mi in enumerate(middle)),0) for alpha in range(2)]


def audit(v, *, return_source=False):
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

    if return_source:
        return source

    counts = dict(coupled_color_coordinates=0, source_label_coordinates=0,
                  source_color_coordinates=0, source_endpoint_bindings=0,
                  facet_terms=0, corner_values=0, birth_gaussian_transforms=0,
                  thirteen_shift_readouts=0, birth_flux_coordinates=0,
                  birth_recursions=0, birth_unfoldings=0, pure_q_birth_values=0,
                  terminating_parameter_sums=0, endpoint_scalar_moments=0,
                  endpoint_double_moments=0, endpoint_polynomial_moments=0,
                  future_minus_pointwise_reductions=0, future_minus_sum_reductions=0,
                  future_plus_pointwise_reductions=0, future_plus_sum_reductions=0,
                  endpoint_residual_recursions=0, endpoint_residual_products=0, vertex_polynomial_moments=0,
                  coupled_endpoint_contractions=0, scalar_target_coordinates=0,
                  all_middle_endpoint_constants=0, physical_leaf_polynomial_contractions=0,
                  gaussian_laurent_reductions=0, twist_two_pure_boundaries=0,
                  coupled_single_endpoint_contractions=0, supported_top_bindings=0,
                  coupled_future_plus_inverse_coordinates=0, coupled_interior_fluxes=0,
                  full_shift_endpoint_contributions=0, exact_corner_products=0,
                  spectral_source_transports=0, spectral_regular_zero_coordinates=0)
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
                        gauged = spectral_source(actual,q,K)
                        next_gauged = spectral_source(nxt,q,q*K if axis == 'k' else K)
                        matrix = spectral_source_label(q,N,K,H,axis)
                        assert act(matrix,gauged) == next_gauged
                        if axis == 'k':
                            assert spectral_source_label_k_regular(q,N,K,H) == matrix
                        counts['spectral_source_transports'] += 12
                c = sg(k+h)*v**(4-k-h)*(1-q)**2/(fac(k)**2*fac(h)**2)
                for alpha in range(2):
                    for beta in range(2):
                        up = leaf(s,k,1) if alpha == 0 else endpoint(s,k,1)
                        um = leaf(s,h,-1) if beta == 0 else endpoint(s,h,-1)
                        assert actual[(alpha*3+2)*2+beta] == c*up*um
                        counts['source_endpoint_bindings'] += 1
        at_zero = spectral_source_label_k_regular(q,N,F(0),F(3,7))
        assert at_zero == [[q if i == j else F(0) for j in range(12)] for i in range(12)]
        counts['spectral_regular_zero_coordinates'] += 144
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
    assert target_row_scalar(q,q**s,q**k,q**h,coeffs) == row
    counts['scalar_target_coordinates'] += 12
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
        N = q**s
        us = [pprod(q**(-s),k)*pprod(q**(s+2),k)/poch(k)**2 for k in range(s+1)]
        def peval(poly,K):
            return sum((c*K**i for i,c in enumerate(poly)),F(0))
        for degree in range(6):
            coeffs = [F((-1 if i % 2 else 1)*(i+1),i+2) for i in range(degree+1)]
            for weighted in (False,True):
                expected = sum((us[k]*q**(k if weighted else 0)*peval(coeffs,q**k)
                                for k in range(s+1)),F(0))
                assert endpoint_polynomial_moment(q,N,coeffs,fs(q),fs(F(1)),weighted) == expected
                counts['endpoint_polynomial_moments'] += 1
        poles = {p:F((-1 if p % 2 else 1)*(p+1),p+2) for p in range(1,5)}
        original_poly = [F(2),F(-3),F(1)]
        for weighted in (False,True):
            e = q if weighted else F(1)
            residual,fluxes = reduce_future_minus(q,N,poles,original_poly,e)
            total = F(0)
            for k in range(s+1):
                K = q**k
                original = peval(original_poly,K)+sum((c/(1-K/(q**p*N))
                                                      for p,c in poles.items()),F(0))
                flux_difference = F(0)
                for p,c in fluxes.items():
                    gp = (1-K)**2/(1-K/(q**p*N))
                    if p == 1:
                        dgp = e*(1-q*q*N*K)-gp
                    else:
                        dgp = e*(1-K/N)*(1-q*q*N*K)/(1-q*K/(q**p*N))-gp
                    flux_difference += c*dgp
                assert original == peval(residual,K)+flux_difference
                counts['future_minus_pointwise_reductions'] += 1
                total += us[k]*q**(k if weighted else 0)*original
            upper = us[-1]*(1-q*q*N*N)*q**(s+1 if weighted else 0)
            expected = endpoint_polynomial_moment(q,N,residual,fs(q),fs(F(1)),weighted)
            expected += fluxes.get(1,0)*upper
            assert expected == total
            counts['future_minus_sum_reductions'] += 1
            positive_poles = {p:F(p-1,p+2) for p in range(2,6)}
            residual,remaining,fluxes = reduce_future_plus(q,N,positive_poles,original_poly,e)
            total = F(0)
            for k in range(s+1):
                K = q**k
                original = peval(original_poly,K)+sum((c/(1-q**p*N*K)
                                                       for p,c in positive_poles.items()),F(0))
                flux_difference = F(0)
                for p,c in fluxes.items():
                    hp = (1-K)**2/(1-q**p*N*K)
                    dhp = e*(1-K/N)*(1-q*q*N*K)/(1-q**(p+1)*N*K)-hp
                    flux_difference += c*dhp
                assert original == peval(residual,K)+remaining/(1-q*q*N*K)+flux_difference
                counts['future_plus_pointwise_reductions'] += 1
                total += us[k]*q**(k if weighted else 0)*original
            remaining_sum = sum((us[k]*q**(k if weighted else 0)/(1-q*q*N*q**k)
                                 for k in range(s+1)),F(0))
            expected = endpoint_polynomial_moment(q,N,residual,fs(q),fs(F(1)),weighted)
            assert total == expected+remaining*remaining_sum
            counts['future_plus_sum_reductions'] += 1
        rs = sum((us[k]/(1-q*q*N*q**k) for k in range(s+1)),F(0))
        z = sg(s)*q**(-s*(s+1)//2)
        ns = s+1
        rn = sum((pprod(q**(-ns),k)*pprod(q**(ns+2),k)/poch(k)**2
                  /(1-q**(ns+2+k)) for k in range(ns+1)),F(0))
        zn = sg(ns)*q**(-ns*(ns+1)//2)
        assert endpoint_residual_step(q,N,rs/z) == rn/zn
        counts['endpoint_residual_recursions'] += 1
        assert endpoint_residual_product(q,s)==rs
        counts['endpoint_residual_products'] += 1
        j = s
        J = q**j
        aj,bj = sg(j)*q**(j*(j+1)//2),sg(j)*q**(-j*(j+1)//2)
        for degree in range(6):
            coeffs = [F(i+2,i+3) for i in range(degree+1)]
            for weighted in (False,True):
                expected = sum((pprod(q**(-j),k)*pprod(q**(j+1),k)/poch(k)**2
                                *q**(k if weighted else 0)*peval(coeffs,q**k)
                                for k in range(j+1)),F(0))
                assert vertex_polynomial_moment(q,J,coeffs,aj,bj,weighted) == expected
                counts['vertex_polynomial_moments'] += 1
        if s <= 3:
            for u in range(4):
                for w in range(4):
                    actual = sum((q**(k*u+h*w)*source(s,k,h)[7]
                                  for k in range(s+1) for h in range(s+1)),F(0))
                    contracted = F(0)
                    for j in range(s+1):
                        J = q**j
                        aj,bj = sg(j)*q**(j*(j+1)//2),sg(j)*q**(-j*(j+1)//2)
                        plus = vertex_polynomial_moment(q,J,[F(0)]*u+[F(1)],aj,bj,True)
                        minus = vertex_polynomial_moment(q,J,[F(0)]*w+[F(1)],aj,bj,False)
                        contracted += sg(j)*v**(3*j*(j+1))*qi(2*j+1)*plus*minus
                    assert actual == framing(s)*contracted
                    counts['coupled_endpoint_contractions'] += 1
        plus_sums = [q/(1-q)*(q**(-(s+1)**2)-1),
                     -q**(-s*s-3*s-2)*(1-q*N)**2/(1-q)**2]
        minus_sums = [sum((v**(-4*j*(j+1))*qi(2*j+1) for j in range(s+1)),F(0)),
                      -q**(s*s+2*s+2)*(1-q**((s+1)**2))/(1-q)]
        for alpha in range(2):
            for beta in range(2):
                actual = sum((source(s,k,h)[(alpha*3+2)*2+beta]
                              for k in range(s+1) for h in range(s+1)),F(0))
                assert actual == v**4*(1-q)**2*plus_sums[alpha]*minus_sums[beta]
                counts['all_middle_endpoint_constants'] += 1
        for degree in range(5):
            coefficients = [F(0)]*degree+[F(1)]
            for eps in (-1,1):
                actual = sum((q**(k*degree)*sg(k)*v**(-k)*leaf(s,k,eps)/fac(k)**2
                              for k in range(s+1)),F(0))
                expected = F(0)
                for j in range(s+1):
                    J = q**j
                    aj,bj = sg(j)*q**(j*(j+1)//2),sg(j)*q**(-j*(j+1)//2)
                    moment = vertex_polynomial_moment(q,J,coefficients,aj,bj,True)
                    expected += sg(j)*v**(3*eps*j*(j+1))*qi(2*j+1)*moment
                assert actual == expected
                counts['physical_leaf_polynomial_contractions'] += 1
        for a,c in ((-1,0),(2,1)):
            coeffs = {t:F(t+8,t+9) for t in range(-5,8)}
            reduced,profile = reduce_gaussian_laurent(q,a,c,coeffs)
            def lev(poly,J):
                return sum((x*J**t for t,x in poly.items()),F(0))
            lhs = sum((q**(a*j*j+c*j)*lev(coeffs,q**j) for j in range(s+1)),F(0))
            rhs = sum((q**(a*j*j+c*j)*lev(reduced,q**j) for j in range(s+1)),F(0))
            rhs += q**(a*(s+1)**2+c*(s+1))*lev(profile,q**(s+1))-lev(profile,F(1))
            assert lhs == rhs
            counts['gaussian_laurent_reductions'] += 1
        def leaf_twist(s,k,twist):
            return sum(((-1 if twist*j % 2 else 1)*v**(twist*j*(j+1))*qi(2*j+1)
                        *fac(j+k)*rf(j-k) for j in range(s+1)),F(0))
        for h in range(7):
            spectral = {0:F(1)}
            for i in range(h):
                lam = qi(i)*qi(i+1)
                factor = {-1:1/v/(1-q)**2,0:-(1+q)/v/(1-q)**2-lam,
                          1:q/v/(1-q)**2}
                nxt = {}
                for t,x in spectral.items():
                    for u,y in factor.items():
                        nxt[t+u] = nxt.get(t+u,0)+x*y
                spectral = nxt
            numerator = {}
            for t,x in spectral.items():
                numerator[t-2] = numerator.get(t-2,0)+x/(1-q)
                numerator[t] = numerator.get(t,0)-q*x/(1-q)
            reduced,profile = reduce_gaussian_laurent(q,-1,0,numerator)
            assert not reduced
            expected = q**(-(s+1)**2)*lev(profile,q**(s+1))-lev(profile,F(1))
            assert leaf_twist(s,h,2) == expected
            counts['twist_two_pure_boundaries'] += 1
        actual_plus = sum((source(s,k,h)[6] for k in range(s+1) for h in range(s+1)),F(0))
        expected_plus = -v**4/qi(s+1)*sum((edge(s,h)*leaf(s,h,-1)*leaf_twist(s,h,2)
                                         for h in range(s+1)),F(0))
        assert actual_plus == expected_plus
        actual_minus = sum((source(s,k,h)[1] for k in range(s+1) for h in range(s+1)),F(0))
        expected_minus = -v**(-6*s*(s+2)-4)/qi(s+1)*sum(
            (edge(s,k)*leaf(s,k,1)*leaf_twist(s,k,4) for k in range(s+1)),F(0))
        assert actual_minus == expected_minus
        counts['coupled_single_endpoint_contractions'] += 2
        assert source(s,s,s)[11] == q**(-s*s-s-2)*poch(2*s+1)**2/poch(s)**4
        counts['exact_corner_products'] += 1
        for h in range(s+1):
            H = q**h
            top = source(s,s,h)
            ct = q*q*N*N/((1-q*N)*(1-q*N*H))
            for alpha,la in enumerate((-q*q*N,F(1))):
                for i,mi in enumerate((ct,F(0),F(1))):
                    for beta in range(2):
                        assert top[(alpha*3+i)*2+beta] == la*mi*top[10+beta]
                        counts['supported_top_bindings'] += 1
            top = source(s,h,s)
            ct = q*q*N*N/((1-q*N)*(1-q*N*H))
            for alpha in range(2):
                for i,mi in enumerate((ct,q*N*(1-N/H)/(1-q*N),F(1))):
                    for beta,lb in enumerate((-1/(q*q*N),F(1))):
                        assert top[(alpha*3+i)*2+beta] == mi*lb*top[(alpha*3+2)*2+1]
                        counts['supported_top_bindings'] += 1
            if s <= 2:
                for p in (3,4):
                    L = 1/(q**p*N)
                    mk = source_label(q,N,L,H,'k')
                    inv = source_label_inverse_k(q,N,L,H)
                    for multiplied in (matrix_product(mk,inv),matrix_product(inv,mk)):
                        assert multiplied == [[F(i==j) for j in range(12)] for i in range(12)]
                        counts['coupled_future_plus_inverse_coordinates'] += 144
                    row = [F(i+1,i+2) for i in range(12)]
                    vrow = [sum((row[i]*inv[i][j] for i in range(12)),F(0))/(1-q*L)**2
                            for j in range(12)]
                    def urow(K):
                        return [x*(1-K)**2/(1-q**(p-1)*N*K) for x in vrow]
                    def dot(left,right):
                        return sum((x*y for x,y in zip(left,right)),F(0))
                    flux_sum = F(0)
                    for k in range(s):
                        K = q**k
                        mn = source_label(q,N,K,H,'k')
                        forward = [sum((urow(q*K)[i]*mn[i][j] for i in range(12)),F(0))
                                   for j in range(12)]
                        difference = [x-y for x,y in zip(forward,urow(K))]
                        flux_sum += dot(difference,source(s,k,h))
                    assert flux_sum == dot(urow(N),source(s,s,h))
                    counts['coupled_interior_fluxes'] += 1
        if s <= 2:
            upper_minus = us[-1]*(1-q*q*N*N)
            for r in range(1,14):
                coeffs = [F(0)]*(r+1)
                coeffs[r] = F(1)
                value = endpoint_direct_coordinate(q,N,coeffs,fs(q),fs(F(1)),rs,upper_minus)
                expected = F(0)
                for k in range(s+1):
                    for h in range(s+1):
                        row = target_row_scalar(q,N,q**k,q**h,coeffs)
                        expected += row[11]*source(s,k,h)[11]
                assert value == expected
                counts['full_shift_endpoint_contributions'] += 1
    return counts


if __name__ == '__main__':
    counts = {}
    for v in (F(2),F(3,2)):
        for name,count in audit(v).items():
            counts[name] = counts.get(name,0)+count
    print(json.dumps(dict(status='exact_compact_source_transcriptions_passed',counts=counts,
                         raw_operator_evaluated=False,jones_colors_computed=False,
                         annihilation_proved=False),indent=2))
