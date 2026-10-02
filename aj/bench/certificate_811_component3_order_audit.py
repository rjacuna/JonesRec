"""Independent actual color-product audit for accepted original0/1/2/3.

Use actual network column-state matrices in descending color order;
compare r2/r3 readouts against the older separable source formulas.
Reject the reversed order with nonconstant live cross coordinates.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix
from certificate_811_local import OUT

def main():
    start=time.perf_counter();network=load(str(OUT/'network_flat_state.sobj'));color=load(str(OUT/'component2_color_separable.sobj'));leaf=load(str(OUT/'component3_leaf_split.sobj'))
    B=PolynomialRing(QQ,names=('v','N','X2','X3'));K=B.fraction_field();v,N,Y,Z=map(K,B.gens());C=network['transports'][3]
    if any(C[i,j] for i in range(4,16) for j in range(4)):raise ArithmeticError('actual source0..3 restriction loses predecessor paths')
    def entry(f,offset):
        def pol(a):
            out=B(0)
            for (aa,b,c,d,e),z in a.dict().items():
                if c or d%2 or e%2:raise ArithmeticError('source readout has incorrect incident powers')
                out+=QQ(z)*v**(aa+offset*b)*N**b*Y**(d//2)*Z**(e//2)
            return out
        return K(pol(f.numerator()))/pol(f.denominator())
    def coefficient(f):return K(f.numerator()(v,N))/f.denominator()(v,N)
    def gp(f,X):
        def pol(a):return sum((coefficient(c)*X**i for i,c in enumerate(a.list())),K(0))
        return pol(f.numerator())/pol(f.denominator())
    def ld(offset):
        f=leaf['leaf_color_diagonal'];return K(f.numerator()(v,N*v**offset,Y,Z))/f.denominator()(v,N*v**offset,Y,Z)
    actual=matrix.identity(K,4);forward=matrix.identity(K,4);records=[]
    for r in range(1,4):
        shifted=matrix(K,4,4,lambda i,j:entry(C[i,j]/C[0,0],r-1));actual=shifted*actual;forward=forward*shifted
        if r<2:continue
        middle=sum((coefficient(color['prefactors'][ell])*gp(color['diagonal_one_index_products'][ell],Y)*gp(color['diagonal_one_index_products'][ell],Z) for ell in range(r)),K(0))
        leaf_off=K(0);prod=K(1)
        for ell in range(r):leaf_off+=prod;prod*=ld(ell)
        proposed=[K(1),leaf_off,middle,leaf_off*middle]
        for coordinate in range(4):
            if actual[0,coordinate]!=proposed[coordinate]:raise ArithmeticError('previous accepted source readout fails actual ordered product')
            if coordinate and actual[0,coordinate]==forward[0,coordinate]:raise ArithmeticError('reversed source order regression did not distinguish live cross')
            records.append(dict(color=r,coordinate=coordinate,actual_descending_readout=actual[0,coordinate],older_source_formula=proposed[coordinate],reversed_readout=forward[0,coordinate],exact_characteristic_zero_equal=True,reversed_order_rejected=coordinate!=0))
    report=dict(knot='8_11',formal_parameters=['v','N','X2','X3'],original_tensor_coordinates=[0,1,2,3],tested_color_offsets=[2,3],exact_actual_source_readout_equalities=len(records),live_cross_reversed_order_rejections=sum(r['reversed_order_rejected'] for r in records),state_matrix_product_convention='C(N*v^(r-1))*...*C(N)',actual_full16_restriction_predecessors_checked=True,older_accepted_source_formulas_preserved=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(records=records,report=report),str(OUT/'component3_ordered_source_audit.sobj'));(OUT/'component3_ordered_source_audit.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
