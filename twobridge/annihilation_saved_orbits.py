"""Alternative exact solver on saved residual orbits; no fusion is repeated.

A defined finite-field image chooses independent coordinate rows only.
Polynomial Bareiss solves the smaller exact system, and the candidate is
checked on EVERY original coordinate before export as a witness.
"""
import argparse
import hashlib
import sys
from pathlib import Path
from sage.all import QQ,GF,PolynomialRing,matrix,vector,lcm
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def run(parent,order):
    store=Store(DEFAULT_DB);design=store.get(parent,'input',0)
    if design is None:raise ValueError('missing parent task')
    B=PolynomialRing(QQ,names=('t','s'));K=B.fraction_field()
    saved=[store.get(parent,'orbit',j) for j in range(order+1)]
    if any(c is None for c in saved):raise ValueError('required orbit not saved')
    rows=[vector(B,c['row']) for c in saved];scales=[K(c['scale']) for c in saved]
    A=matrix(K,rows).transpose()
    F=GF(1000003)
    probe=matrix(F,[[F(c(2,3)) for c in row] for row in rows]).transpose()
    pivots=probe.transpose().pivots()
    if len(pivots)!=order:raise ValueError('probe does not show the required rank')
    small=A.matrix_from_rows(pivots)
    sys.path.insert(0,str(ROOT/'aj'))
    from multitelescoping import fraction_free_kernel
    print('BAREISS saved orbit submatrix',small.dimensions(),flush=True)
    candidates=fraction_free_kernel(small)
    w=next((c for c in candidates if c[-1]),None)
    if w is None or A*w!=0:raise ValueError('candidate fails original full-coordinate dependence')
    R=[c/g for c,g in zip(w,scales)];common=lcm([c.denominator() for c in R])
    R=[K(common*c) for c in R]
    result={'schema':'saved-orbit-exact-left-multiple-witness-v1','parent':parent,
            'stored_H':design['stored_H'],'left_multiplier':list(map(str,R)),
            'left_multiplier_order':order,'exact_full_coordinate_dependence':True,
            'selected_coordinate_rows':list(map(int,pivots)),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    task=digest(result);store.put(task,'result',0,result)
    print('SAVED',immutable_export('saved_orbit_left_multiple',result),flush=True)
    return result


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('parent');ap.add_argument('order',type=int)
    a=ap.parse_args();run(a.parent,a.order)
