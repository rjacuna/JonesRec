"""Synthetic exact-dispatch gate: both actions, original ordering and fallback."""
import json,sys
from copy import copy
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj/bench')]
from sage.all import PolynomialRing,QQ,matrix,vector
from source_color174_rational_matrix_action import SourceColor174RowAction
from bulk_flat_rational_matrix_action import BulkFlatRowAction

def main():
    P=PolynomialRing(QQ,['v','N']);F=P.fraction_field();U=PolynomialRing(F,'Z');K=U.fraction_field();Z=K(U.gen());v,N=map(K,P.gens())
    R=v*v*N*N/((Z-v*v*N*N)*(v**4*N*N*Z-1));S=-v**10*N**6*Z/((v**6*N**4-1)*(v**4*N*N*Z-1))
    T=-v**14*N**6*(v**6*N**4-1)*(v**4*N**2-Z)/((v**10*N**4-1)*(v**4*N**2*Z-1))
    M=matrix(K,174,174,sparse=True);C=matrix(K,174,174,sparse=True)
    for i,j,a in [(0,0,K(2)),(2,3,Z+v),(64,65,1/Z),(65,80,N),(81,86,v/Z),(86,81,Z-N)]:
        M[2*i,2*j]=R*a;M[2*i,2*j+1]=S*a;M[2*i+1,2*j+1]=a
        C[2*i,2*j]=T*a;C[2*i,2*j+1]=T*a;C[2*i+1,2*j+1]=a
    dispatcher=SourceColor174RowAction(K,M,C);baseline=BulkFlatRowAction(K)
    row=vector(K,[K(i+1)/(Z+v) for i in range(174)]);checks=0
    for A in [M,C,M,C]:
        if not dispatcher.equal(dispatcher(row,A),baseline(row,A)):
            raise ArithmeticError('exact source/color dispatch failed')
        checks+=1
    for A in [M,C]:
        if dispatcher(vector(K,174),A)!=vector(K,174):raise ArithmeticError('zero-row dispatch')
        checks+=1
    for A in [M,C]:
        unrelated=copy(A);unrelated[1,0]+=1
        if not dispatcher.equal(dispatcher(row,unrelated),baseline(row,unrelated)):
            raise ArithmeticError('identity-only full-matrix fallback')
        checks+=1
    small=matrix(K,[[1,Z],[0,1]]);r=vector(K,[1,2])
    if dispatcher(r,small)!=r*small:raise ArithmeticError('unrelated dimension fallback')
    checks+=1
    if not dispatcher.equal(vector(K,[dispatcher.from_flat(dispatcher.to_flat(x)) for x in row]),row):
        raise ArithmeticError('inherited conversion interface')
    checks+=1
    print(json.dumps(dict(status='exact_source_color_dispatch_selftest_passed',checks=checks,actual_physical_row_produced=False)),flush=True)
if __name__=='__main__':main()
