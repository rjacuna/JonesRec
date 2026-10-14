"""Modular universal Casoratians, bivariate interpolation and integer CRT.

Samples discover an operator. Only algebra.verify_universal certifies it.
Every sample is immutable and reusable across support/prime expansion.
"""
from itertools import combinations
from math import comb
from sage.all import GF, QQ, ZZ, matrix, previous_prime, rational_reconstruction, PolynomialRing
from .algebra import F, R, q, Q, trim, encode_op, decode_op, verify_universal


def evaluate(a, g, z, p):
    def poly(f):
        return sum((int(c.numerator())*pow(int(c.denominator()),-1,p)*pow(g,int(e),p)*pow(z,int(j),p)
                    for (e,j),c in f.dict().items()),0)%p
    den=poly(a.denominator())
    if not den:raise ValueError('sample pole')
    return poly(a.numerator())*pow(den,-1,p)%p


def det_mod(M,p):
    M=[row[:] for row in M];n=len(M);out=1
    for j in range(n):
        pivot=next((i for i in range(j,n) if M[i][j]),None)
        if pivot is None:return 0
        if pivot!=j:M[pivot],M[j]=M[j],M[pivot];out=-out
        a=M[j][j];out=out*a%p;iv=pow(a,-1,p)
        for i in range(j+1,n):
            b=M[i][j]*iv%p
            for t in range(j+1,n):M[i][t]=(M[i][t]-b*M[j][t])%p
    return out%p


def sample(P,k,p,g,z):
    """First row dependence at independent q=g,Q=z; no symbolic exterior matrix."""
    P=trim(P);r=len(P)-1;dim=comb(r,k);length=dim+k
    if not 1<=k<=r or not P[0] or not ZZ(p).is_prime() or not g%p or not z%p:
        raise ValueError('invalid ordinary Casoratian sample')
    if any(pow(g,i,p)==1 for i in range(1,length+1)):
        raise ValueError('short multiplicative orbit')
    rows=[[int(i==j) for j in range(r)] for i in range(r)]
    for t in range(r,length):
        n=t-r;at=z*pow(g,n,p)%p;coeff=[evaluate(a,g,at,p) for a in P]
        if not coeff[-1]:raise ValueError('leading coefficient vanishes at sample')
        inv=pow(coeff[-1],-1,p)
        rows.append([-sum(coeff[i]*rows[n+i][j] for i in range(r))*inv%p for j in range(r)])
    subsets=list(combinations(range(r),k));pivots={}
    for t in range(dim+1):
        v=[det_mod([[rows[t+a][j] for j in I] for a in range(k)],p) for I in subsets]
        relation=[0]*(dim+1);relation[t]=1
        for j,(b,w) in sorted(pivots.items()):
            a=v[j]
            if a:
                v=[(x-a*y)%p for x,y in zip(v,b)]
                relation=[(x-a*y)%p for x,y in zip(relation,w)]
        pivot=next((j for j,a in enumerate(v) if a),None)
        if pivot is None:
            return {'p':int(p),'g':int(g),'z':int(z),'order':t,'relation':relation[:t+1]}
        inv=pow(v[pivot],-1,p)
        pivots[pivot]=([a*inv%p for a in v],[a*inv%p for a in relation])
    raise AssertionError('exterior dimension exceeded')


def interpolate(samples,dq,dQ):
    """All monic coefficients share a denominator; nullity one fixes normalization."""
    p=samples[0]['p'];s=samples[0]['order'];cells=[(e,j) for e in range(dq+1) for j in range(dQ+1)]
    if s<1 or any(x['p']!=p or x['order']!=s for x in samples):raise ValueError('mixed sample profile')
    n=len(cells);rows=[]
    for x in samples:
        vals=[pow(x['g'],e,p)*pow(x['z'],j,p)%p for e,j in cells]
        for i in range(s):
            row=[0]*((s+1)*n);row[i*n:(i+1)*n]=vals
            row[s*n:]=[-x['relation'][i]*v%p for v in vals];rows.append(row)
    kernel=matrix(GF(p),rows).right_kernel()
    if kernel.dimension()==0:return None
    v=next((v for v in kernel.basis() if any(v[s*n:])),None)
    if v is None:return None
    # Remove polynomial gauge multiples, including slack in one degree axis.
    T=PolynomialRing(GF(p),names=('q','Q'))
    tq,tQ=T.gens();polys=[sum((v[t*n+i]*tq**e*tQ**j for i,(e,j) in enumerate(cells)),T(0)) for t in range(s+1)]
    common=polys[-1]
    for f in polys[:-1]:common=common.gcd(f)
    polys=[T(f/common) for f in polys]
    pivot=next((i for i,cell in enumerate(cells) if polys[-1].monomial_coefficient(tq**cell[0]*tQ**cell[1])),None)
    if pivot is None:return None
    scale=polys[-1].monomial_coefficient(tq**cells[pivot][0]*tQ**cells[pivot][1])
    values=[int(f.monomial_coefficient(tq**cell[0]*tQ**cell[1])/scale) for f in polys for cell in cells]
    return {'p':int(p),'order':s,'cells':cells,'denominator_pivot':pivot,'coefficients':values}



def crt_join(a,modulus,b,p):
    if not modulus:return list(b),p
    if modulus%p==0:raise ValueError('duplicate CRT prime')
    inv=pow(modulus%p,-1,p)
    return [x+modulus*((y-x)%p*inv%p) for x,y in zip(a,b)],modulus*p


def reconstruct(table,modulus,profile):
    vals=[QQ(rational_reconstruction(ZZ(a),ZZ(modulus))) for a in table]
    cells=profile['cells'];n=len(cells);s=profile['order']
    polys=[sum((vals[t*n+i]*q**e*Q**j for i,(e,j) in enumerate(cells)),R(0)) for t in range(s+1)]
    if not polys[-1]:raise ValueError('zero reconstructed denominator')
    return [F(a)/F(polys[-1]) for a in polys[:-1]]+[F(1)]


def build(P,k,store=None,task=None,start_degree=1,max_degree=None,primes_per_degree=4,progress=None):
    """Adaptive discovery, stopping only at an EXACT universal identity.

    Explicit max_degree is a bounded diagnostic, never an exclusion proof.
    Sample facts contain arithmetic, while progress/timings belong to events.
    """
    P=trim(P)
    if not P or not P[0]:raise ValueError('ordinary nonzero input required')
    if k==1:return {'operator':encode_op(P),'k':k,'verification':'exact-universal-identity','construction':'identity'}
    degree=start_degree
    while max_degree is None or degree<=max_degree:
        table=[];modulus=0;profile=None;accepted=[]
        prime=ZZ(536870909);pi=0;last_candidate=None;failed_images=0
        while True:
            if pi:prime=previous_prime(prime)
            pi+=1
            p=int(prime);points=[];s=None;side=2*degree+3;needed=side**2
            for point in range(needed*3):
                # Deterministic independent coordinates; grids are discovery only.
                g=(17+(point//side)*37)%p;z=(29+(point%side)*71)%p
                address={'k':k,'p':p,'g':g,'z':z}
                from .storage import digest
                key=digest(address)
                value=store.get(task,'sample',key) if store else None
                if value is None:
                    try:value=sample(P,k,p,g,z)
                    except ValueError:continue
                    if store:store.put(task,'sample',key,value)
                if s is None or value['order']>s:s=value['order'];points=[]
                if value['order']==s:points.append(value)
                if len(points)>=needed:break
            if not points:
                failed_images+=1
                if profile is None and failed_images>=primes_per_degree:break
                continue
            image=interpolate(points,degree,degree)
            if image is None:
                failed_images+=1
                if failed_images>=primes_per_degree:break
                continue
            failed_images=0
            shape={a:image[a] for a in ('order','cells','denominator_pivot')}
            if profile is not None and shape!=profile:
                # Exceptional primes can lower the observed cyclic rank or
                # erase the first denominator coefficient. Prefer maximal
                # rank and, at that rank, the earliest normalization pivot.
                better=(shape['order']>profile['order'] or
                        (shape['order']==profile['order'] and
                         shape['denominator_pivot']<profile['denominator_pivot']))
                if not better:continue
                table=[];modulus=0;accepted=[];last_candidate=None
            profile=shape;table,modulus=crt_join(table,modulus,image['coefficients'],p);accepted.append(p)
            if progress:progress({'stage':'crt','degree':degree,'prime':p,'order':s,'modulus_bits':int(modulus.bit_length())})
            try:
                W=reconstruct(table,modulus,profile)
            except (ValueError,ZeroDivisionError,ArithmeticError):continue
            candidate=encode_op(W)
            try:verify_universal(P,k,W)
            except (ValueError,ZeroDivisionError,ArithmeticError):
                # A stable but false interpolant indicates insufficient support.
                # Failed rational reconstruction instead extends the CRT modulus
                # without any fixed coefficient-height or prime budget.
                if candidate==last_candidate and len(accepted)>=primes_per_degree:break
                last_candidate=candidate
                continue
            result={'operator':encode_op(W),'k':k,'verification':'exact-universal-identity',
                    'construction':'modular-universal-minors-CRT','support_degree':[degree,degree],
                    'primes':accepted,'crt_modulus':str(modulus)}
            if store:store.put(task,'casoratian',k,result)
            return result
        degree+=1
    return {'status':'open','reason':'explicit reconstruction degree bound exhausted','k':k}
