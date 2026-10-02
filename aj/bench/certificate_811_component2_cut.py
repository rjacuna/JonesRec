"""Exact first-axis quotient for the actual middle-top source coordinate.

The top positive two-index vertex separates the remaining diagonal
connection.  Cross entries and explicit first-axis correction fluxes are
retained.  This local rewrite does not prove any target annihilation.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT


def main():
    start=time.perf_counter();network=load(str(OUT/'network_flat_state.sobj'))
    scalar=load(str(OUT/'axis1_quotient_formal.sobj'))
    B=PolynomialRing(QQ,names=('v','N','X2','X3'));K=B.fraction_field()
    v,N,X2,X3=map(K,B.gens());R=PolynomialRing(K,'X1');X1=R.gen();L=R.fraction_field()
    def square(f):
        def poly(p):
            out=R(0)
            for (a,b,c,d,e),z in p.dict().items():
                if c%2 or d%2 or e%2:raise ArithmeticError('source incident exponent is odd')
                out+=QQ(z)*v**a*N**b*X1**(c//2)*X2**(d//2)*X3**(e//2)
            return out
        return L(poly(f.numerator()))/poly(f.denominator())
    def scalar_entry(f):return L(f.numerator()(v,N,X2,X3))/f.denominator()(v,N,X2,X3)
    def no_first(f):
        if f.numerator().degree() or f.denominator().degree():
            raise ArithmeticError('top relative transport depends on first index')
        return K(f.numerator()[0])/f.denominator()[0]
    basis=[L(1),L(1)/(X1-1/(v**4*N**2))]
    rho=square(network['scalar_index_ratios'][0]*network['transports'][0][0,0]);x0=v**2*N**2
    def shift(f):return L(f.numerator()(v**2*X1))/f.denominator()(v**2*X1)
    def difference(f):return rho*shift(f)-f
    records=[];blocks=[];exact=0
    for direction in [1,2]:
        actual=network['transports'][direction]
        relative_cross=no_first(square(actual[0,2]/actual[0,0]))
        relative_top=no_first(square(actual[2,2]/actual[0,0]))
        M=scalar['transports'][direction-1].apply_map(lambda f:K(scalar_entry(f))).change_ring(K)
        # The saved correction lives in QQ(v,N,X2,X3)(X1).  Its coefficient
        # field is canonically identified with the new one above.
        def flux_poly(p):
            return R([K(z.numerator()(v,N,X2,X3))/z.denominator()(v,N,X2,X3) for z in p.list()])
        flux=vector(L,[L(flux_poly(f.numerator()))/flux_poly(f.denominator())
                       for f in scalar['correction_fluxes'][direction-1]])
        block=matrix(K,4,4)
        for i in range(2):
            for j in range(2):
                block[i,j]=M[i,j];block[i,j+2]=relative_cross*M[i,j]
                block[i+2,j+2]=relative_top*M[i,j]
        original_rho=square(network['scalar_index_ratios'][direction])
        for source_state,target_state,multiplier in [(0,0,K(1)),(0,2,relative_cross),(2,2,relative_top)]:
            for i in range(2):
                source=original_rho*square(actual[source_state,target_state])*basis[i]
                restored=sum((L(multiplier*M[i,j])*basis[j] for j in range(2)),L(0))
                correction=multiplier*flux[i]
                if source!=difference(correction)+restored:
                    raise ArithmeticError(f'original-source first-axis quotient correction failed: direction{direction+1}, {source_state}->{target_state}, basis{i}')
                records.append(dict(direction=direction+1,source_state=source_state,target_state=target_state,
                    basis_index=i,source=source,correction_flux=correction,remainder=restored))
                exact+=1
        blocks.append(block)
    top_second=blocks[0].submatrix(2,2,2,2)
    if any(f.numerator().degree(B.gen(3)) or f.denominator().degree(B.gen(3)) for f in top_second.list()):
        raise ArithmeticError('second-axis quotient fails source cut')
    top_third=blocks[1].submatrix(2,2,2,2)
    if top_third[0,1] or top_third[1,0] or top_third[0,0]!=top_third[1,1]:
        raise ArithmeticError('third-axis top quotient is not scalar')
    if any(top_third[0,0].numerator().degree(B.gen(i)) or top_third[0,0].denominator().degree(B.gen(i)) for i in [2]):
        raise ArithmeticError('third-axis quotient fails source cut')
    report=dict(knot='8_11',actual_state_coordinates=[0,2],first_axis_quotient_dimension=4,
        exact_original_source_flux_replays=exact,second_axis_top_block_independent_X3=True,
        third_axis_top_block_scalar_independent_X2=True,relative_cross_entries_retained=True,
        formal_characteristic_zero=True,target_reduced=False,full16_state_flux_found=False,
        source_support_guards_kernel_proved=False,boundaries_certified=False,ann_all_proved=False,
        seconds=time.perf_counter()-start)
    save(dict(field=K,blocks=blocks,records=records,scalar_first_axis_ratio=rho,
              quotient_basis=basis,top_second_connection=top_second,top_third_connection=top_third,
              report=report),str(OUT/'component2_cut_quotient.sobj'))
    (OUT/'component2_cut_quotient.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
