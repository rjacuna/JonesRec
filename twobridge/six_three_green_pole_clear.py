"""H-guided left multiples: clear rational Green poles before quantum lifting.

Unlike the fixed order-six Laurent search, this constructs P0**power using
Ore multiplication (P0=Rraw*Hstored) and solves its first quantum current.
The reciprocal meridian variable is replaced by z=u+u^-1, halving the
coefficient system. Success is explicitly only modulo (t+1)^2.
"""
import argparse
import hashlib
import json
import time
from pathlib import Path

from sage.all import QQ, PolynomialRing, LaurentPolynomialRing, matrix, vector, lcm
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def ore_product(a,b,ring):
    q,s=ring.gens();out={}
    def shift(c,i):return ring({(e+i*j,j):v for (e,j),v in ring(c).dict().items()})
    for i,c in a.items():
        for j,d in b.items():out[i+j]=out.get(i+j,ring(0))+c*shift(d,i)
    return {i:c for i,c in out.items() if c}


def reciprocal_polynomial(c, target):
    """Descend an inversion-invariant Laurent fraction to Q(s)[z]."""
    field=c.parent();u=field.gen();z=target.gen()
    numerator=c.numerator();den=c.denominator()
    if len(den.dict())!=1:raise ValueError('non-Laurent reciprocal target')
    (exponent,scale),=den.dict().items()
    terms={int(i-exponent):a/scale for i,a in numerator.dict().items()}
    if any(terms.get(-i,0)!=a for i,a in terms.items()):
        raise ValueError('target is not inversion invariant')
    out=target(terms.get(0,0));a,b=target(2),z
    for i in range(1,max(map(abs,terms),default=0)+1):
        out+=terms.get(i,0)*b;a,b=b,z*b-a
    assert field(out(u+1/u))==c
    return out


def run(power=2):
    if power<1:raise ValueError('positive Ore power required')
    started=time.time();store=Store(DEFAULT_DB)
    inputs={name:json.loads((ROOT/'aj/data'/name).read_text()) for name in (
        'six_three_PChat_unboiling_candidate_fcea76fa3538d7ba.json',
        'six_three_classical_green_73c52db962847de5.json',
        'six_three_classical_intertwiner_e73f723f3cb3a27b.json',
        'six_three_Green_first_jet_1d76b100efe2163f.json')}
    candidate,classical,reference,jet=inputs.values()
    source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    design={'schema':'six-three-Green-pole-clearing-v1','power':power,
            'source_sha256':source,'input_sha256':{k:digest(v) for k,v in inputs.items()}}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:print('REUSED',task,flush=True);return old
    ring=LaurentPolynomialRing(QQ,names=('q','s'))
    P0={i:ring({(e,j):c for e,j,c in rows}) for i,rows in enumerate(candidate['candidate'])}
    P={0:ring(1)}
    for _ in range(power):P=ore_product(P,P0,ring)
    d=max(P)
    store.put(task,'operator',0,[[[int(e),int(j),int(c)] for (e,j),c in sorted(P[i].dict().items())] for i in range(d+1)])
    KS=PolynomialRing(QQ,'s').fraction_field();s=KS.gen()
    ZR=PolynomialRing(KS,'z');z=ZR.gen()
    UR=PolynomialRing(KS,'u');F=UR.fraction_field();u=F.gen()
    Z=u+1/u-s-1/s;Z1=-4*(d+1)*(s-1/s)
    reverse=sum(sum(KS(c)*s**j for e,j,c in rows)*Z**(6-i)
                for i,rows in enumerate(candidate['candidate']))
    R0=vector(F,[F(c)*(s-1/s)**2*reverse**(power-1) for c in classical['ordinary_R']])
    def transport(c):
        X=PolynomialRing(QQ,'x').fraction_field();c=X(c)
        def sub(p):
            if any(j%2 for j in p.dict()):raise ValueError('odd meridian degree')
            return sum(F(a)*(u+2+1/u)**(j//2) for j,a in p.dict().items())
        return sub(c.numerator())/sub(c.denominator())
    U0,U1=[matrix(F,[[transport(c) for c in row] for row in jet['diagram_jet'][name]])
           for name in ('U0','U1')]
    kp=(u-s)/(1-s*u);km=(1-s*u)/(u-s)
    kp1=2*kp-4*(d+1)*s/(1-s*u)+4*(d+2)*s*u*(u-s)/(1-s*u)**2
    km1=2*km-4*(d+1)*s*u/(u-s)+4*(d+2)*s*(1-s*u)/(u-s)**2
    D=(kp+km)*matrix.identity(F,7)-U0
    targets=[F(0),F(0)]
    for i,p in P.items():
        c0=sum(KS(c)*s**j for (e,j),c in p.dict().items())
        c1=sum(4*e*KS(c)*s**j for (e,j),c in p.dict().items())
        a,b=F(1),F(0)
        for j in range(i+1,d+1):a,b=a*Z,b*Z-4*(j+1)*(s-1/s)*a
        targets[0]+=c0*a;targets[1]+=c1*a+c0*b
    e0=vector(F,[1]+[0]*6)
    assert D*(Z*R0)==(u-1/u)*targets[0]*e0
    known=D*(Z1*R0)+(kp1+km1)*(Z*R0)+4*u*(kp-km)*(Z*R0).apply_map(lambda c:c.derivative(u))-U1*(Z*R0)
    rhs=(u-1/u)*targets[1]*e0-known
    A=(Z*D).apply_map(lambda c:reciprocal_polynomial(c,ZR))
    b=(rhs/(u-1/u)).apply_map(lambda c:reciprocal_polynomial(c,ZR))
    store.put(task,'reciprocal_system',0,{'matrix':[[str(c) for c in row] for row in A.rows()],
                                        'target':list(map(str,b))})
    degree=max(reciprocal_polynomial(c/(u-1/u),ZR).degree() for c in R0)
    print('TASK',task,'order',d,'reciprocal current degree',degree,'setup seconds',round(time.time()-started,2),flush=True)
    # The proposed clearing preserves Laurent degree; solve its entire
    # coefficient identity, rather than testing a finite orbit of k or N.
    specs=[(j,h) for h in range(degree+2) for j in range(7)]
    columns=[z**h*A.column(j) for j,h in specs]
    height=1+max(c.degree() for col in columns+[b] for c in col)
    system=matrix(KS,[[col[j][h] for col in columns] for j in range(7) for h in range(height)])
    target=vector(KS,[b[j][h] for j in range(7) for h in range(height)])
    print('solving reciprocal system',system.dimensions(),'seconds',round(time.time()-started,2),flush=True)
    try:solution=system.solve_right(target)
    except ValueError:solution=None
    result={'design':design,'task':task,'order':d,'modulus':'(t+1)^2',
            'current_found':solution is not None,'system_dimensions':list(system.dimensions()),
            'generic_quantum_peripheral_membership_proved':False,'actual_C_annihilation_proved':False,
            'boundary_certificate_checked':False,'right_factor_stored_H_preserved_by_construction':True,
            'elapsed_seconds':time.time()-started}
    if solution is not None:
        r=vector(ZR,7)
        for c,(j,h) in zip(solution,specs):r[j]+=c*z**h
        assert A*r==b
        R1=vector(F,[(u-1/u)*F(c(u+1/u)) for c in r])
        assert D*(Z*R1)==rhs
        result.update({'R0':list(map(str,R0)),'R1_reciprocal_polynomials':list(map(str,r)),
                       'exact_generic_s_u_first_order_identity':True,
                       'R1_max_reciprocal_degree':int(max(c.degree() for c in r))})
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('six_three_Green_pole_clear',result),'seconds',round(time.time()-started,2),flush=True)
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--power',type=int,default=2)
    args=parser.parse_args();run(args.power)
