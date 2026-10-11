"""Replay a modular Green receipt without using the certificate search.

Checks the literal Ore product with the bound stored H, the complete
rational current identity, and its two upper support zeros. This is a
single-field-parameter certificate, never a generic quantum proof.
"""
import argparse,json
from pathlib import Path
from sage.all import GF,PolynomialRing,matrix,vector
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB


def verify(receipt):
    if not receipt['certificate_found']:raise ValueError('receipt has no certificate')
    store=Store(DEFAULT_DB);design=receipt['design']
    trace=store.get(design['trace_task'],'result',0)
    if digest(trace)!=design['trace_sha256']:raise ValueError('trace binding mismatch')
    cert=receipt['certificate'];field=GF(trace['design']['prime'])
    PS=PolynomialRing(field,'s');K=PS.fraction_field();s=K.gen()
    UP=PolynomialRing(K,'u');F=UP.fraction_field();u=F.gen()
    ZP=PolynomialRing(K,'z');z=ZP.gen();q=field(trace['q']);v=field(trace['v'])
    U=matrix(ZP,trace['U']).apply_map(lambda p:F(p(u+1/u)))
    H=[sum(K(c)*s**j for i,j,c in trace['H_coefficients'] if i==h)
       for h in range(1+max(i for i,j,c in trace['H_coefficients']))]
    left=list(map(K,cert['left_multiplier']));P=list(map(K,cert['operator']))
    d=len(P)-1
    expected=[sum(left[j]*H[h](s=q**j*s) for j in range(len(left))
                  for h in range(len(H)) if j+h==i) for i in range(d+1)]
    if P!=expected or not P[-1]:raise ValueError('literal Ore right factor check failed')
    a=q**(d+1)*s;Z=u+1/u-a-1/a
    reciprocal=list(map(ZP,cert['current_reciprocal_polynomials']))
    if any(c.denominator()!=1 for p in reciprocal for c in p):raise ValueError('uncleared current scalar denominator')
    current=vector(F,[Z*(u-1/u)*p(u+1/u) for p in reciprocal])
    shift=lambda c,i:c.numerator()(q**i*u)/c.denominator()(q**i*u)
    actual=v*(u-a)/(1-q*a*u)*current.apply_map(lambda c:shift(c,1))
    actual+=v*(1-a*u)/(u-q*a)*current.apply_map(lambda c:shift(c,-1))-U*current
    rhs=F(0)
    for i,coefficient in enumerate(P):
        alpha=F(1)
        for h in range(i+1,d+1):alpha*=u+1/u-q**(h+1)*s-q**(-h-1)/s
        rhs+=coefficient*alpha
    target=vector(F,[(u-1/u)*rhs]+[0]*(U.nrows()-1))
    if actual!=target:raise ValueError('whole rational identity failed')
    for c in current:
        if c(u=a) or c(u=1/a) or c(u=1/u)!=-c:raise ValueError('support/inversion check failed')
        if len(c.denominator().dict())!=1:raise ValueError('non-Laurent meridian denominator')
    if any(c.denominator()!=1 for c in left+P):raise ValueError('uncleared scalar denominator')
    return {'operator_order':d,'right_factor_stored_H':True,
            'whole_rational_identity':True,'support_edge_zeros':True,
            'scope':'one finite field and skein parameter; not an all-q proof'}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('receipt');args=p.parse_args()
    print(verify(json.loads(Path(args.receipt).read_text())))
