"""Exact coefficient descent for saved trace orbits, then full-coordinate replay.

The gauge c_i=t^(2i) c'_i often makes the trace equation rational in t^4.
Detect this from every polynomial monomial; do not assume it. Solving in
u=t^4 reduces polynomial degrees. The exported multiplier is checked in
the original QQ(t,s) coordinates before it can be used as a witness.
"""
import argparse
import hashlib
import sys
from pathlib import Path
from sage.all import QQ,GF,PolynomialRing,matrix,vector,lcm,gcd
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def run(parent,order,method='bareiss'):
    store=Store(DEFAULT_DB);design=store.get(parent,'input',0)
    if design is None:raise ValueError('missing parent task')
    rank=len(design['trace']['initial'])
    B=PolynomialRing(QQ,names=('t','s'));K=B.fraction_field();t,s=map(K,B.gens())
    C=PolynomialRing(QQ,names=('u','s'));F=C.fraction_field();u,ss=map(F,C.gens())
    saved=[store.get(parent,'orbit',j) for j in range(order+1)]
    if any(c is None for c in saved):raise ValueError('required orbit not saved')
    original=[vector(B,c['row']) for c in saved];scales=[K(c['scale']) for c in saved]
    rows=[];factors=[]
    for row in original:
        shifted=[{(i+2*(col%rank),j):a for (i,j),a in c.dict().items()} for col,c in enumerate(row)]
        powers=[i for c in shifted for i,j in c]
        low=min(powers)
        if any((i-low)%4 for i in powers):raise ValueError('trace orbit does not descend under the detected gauge')
        normalized=vector(C,[C({((i-low)//4,j):a for (i,j),a in c.items()}) for c in shifted])
        content=gcd(list(normalized))
        rows.append(vector(C,[c//content for c in normalized]))
        factors.append((low,F(content)))
    A=matrix(F,rows).transpose();probe=matrix(GF(1000003),[[c(16,3) for c in row] for row in rows]).transpose()
    pivots=probe.transpose().pivots()
    if len(pivots)!=order:raise ValueError('probe does not exhibit requested rank')
    small=A.matrix_from_rows(pivots)
    print('DESCENT',method,small.dimensions(),'max total degree',max(c.total_degree() for row in rows for c in row),flush=True)
    if method=='bareiss':
        sys.path.insert(0,str(ROOT/'aj'));from multitelescoping import fraction_free_kernel
        candidates=fraction_free_kernel(small)
    else:candidates=small.right_kernel().basis()
    w=next((c for c in candidates if c[-1]),None)
    if w is None or A*w!=0:raise ValueError('candidate fails complete descended matrix')
    def lift(c):
        c=F(c)
        def sub(p):return sum(K(a)*t**(4*i)*s**j for (i,j),a in p.dict().items())
        return sub(c.numerator())/sub(c.denominator())
    R=[lift(c)*t**(-low)/lift(content)/scale for c,(low,content),scale in zip(w,factors,scales)]
    common=lcm([c.denominator() for c in R]);R=[K(common*c) for c in R]
    if sum((c*g*vector(K,row) for c,g,row in zip(R,scales,original)),vector(K,len(original[0])))!=0:
        raise ValueError('candidate fails original t,s orbit identity')
    result={'schema':'saved-orbit-exact-descent-witness-v1','parent':parent,'method':method,
            'stored_H':design['stored_H'],'left_multiplier':list(map(str,R)),
            'left_multiplier_order':order,'exact_original_coordinate_dependence':True,
            'descent':'column gauge t^(2*(i mod rank)); row monomial and gcd removed; u=t^4',
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    task=digest(result);store.put(task,'result',0,result)
    print('SAVED',immutable_export('saved_orbit_descent_left_multiple',result),flush=True)
    return result


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('parent');ap.add_argument('order',type=int)
    ap.add_argument('--method',choices=['bareiss','field'],default='bareiss')
    a=ap.parse_args();run(a.parent,a.order,a.method)
