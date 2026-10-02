"""Exact actual0/4 five-function first-axis quotient transports.

Keep both original coordinate rows, all0->4 forcing and correction fluxes.
Every induced row is replayed against the original weighted source. The
five rational chart functions do not identify finite sums at singular faces.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix
from certificate_811_local import OUT
from certificate_811_axis_reduction import reduce_first_axis
from certificate_811_component4_firstaxis import reduce_top_axis

def main():
    start=time.perf_counter();network=load(str(OUT/'network_flat_state.sobj'));cut=load(str(OUT/'component4_firstaxis_formal_colors4.sobj'))
    K=cut['field'];v,N,Y,Z=map(K,K.ring().gens());R=cut['source_diagonal'].parent().ring();X=R.gen();L=R.fraction_field()
    rho0,cross,rho4=[cut[k] for k in ['source_diagonal','source_cross','top_diagonal']];p=1/(v**4*N**2)
    def square(f):
        def pol(p0):
            out=R(0)
            for (a,b,c,d,e),z in p0.dict().items():
                if c%2 or d%2 or e%2:raise ArithmeticError('odd source exponent')
                out+=QQ(z)*v**a*N**b*X**(c//2)*Y**(d//2)*Z**(e//2)
            return out
        return L(pol(f.numerator()))/pol(f.denominator())
    def shift(b):return L(b.numerator()(v**2*X))/b.denominator()(v**2*X)
    def delta0(b):return rho0*shift(b)-b
    def delta4(b):return rho4*shift(b)-b
    basis=[L(1),L(1)/(X-p),L(1),L(X),L(1)/(X-p)]
    records=[];connections=[]
    for direction in [1,2,3]:
        original=network['transports'][direction];gauge=network['scalar_index_ratios'][direction] if direction<3 else network['scalar_color_ratio']
        M=matrix(L,2,2,lambda i,j:square(gauge*original[[0,4][i],[0,4][j]]));rows=[];direction_records=[]
        for i,b in enumerate(basis):
            state=0 if i<2 else 1
            shifted=L(1)/(X-p/v**2) if direction==3 and i in [1,4] else b
            src0=shifted*M[state,0];src4=shifted*M[state,1]
            lower=reduce_first_axis(src0,rho0,v,N,Y,3)
            upper=reduce_top_axis(src4-cross*shift(lower['flux']),rho4,v,N,3)
            remainder=lower['remainder']+upper['remainder'];rows.append(remainder)
            if src0!=delta0(lower['flux'])+remainder[0]+remainder[1]/(X-p):raise ArithmeticError('actual lower transport replay failed')
            if src4!=cross*shift(lower['flux'])+delta4(upper['flux'])+remainder[2]+remainder[3]*X+remainder[4]/(X-p):raise ArithmeticError('actual upper transport replay failed')
            record=dict(direction=direction+1,basis_index=i,original_source=[src0,src4],lower_flux=lower['flux'],upper_flux=upper['flux'],remainder=remainder,exact_original_coupled_identity=True)
            records.append(record);direction_records.append(record)
        connections.append(matrix(K,rows));print(json.dumps(dict(phase='actual_coupled_first_axis_transport',direction=direction+1,exact_rows=5,seconds=time.perf_counter()-start)),flush=True)
    def shift_parameter(f,axis):
        xs=list(map(K,K.ring().gens()));idx=[2,3,1][axis];xs[idx]*=v if idx==1 else v**2
        return K(f.numerator()(*xs))/f.denominator()(*xs)
    flat=[]
    for i in range(3):
        for j in range(i):
            lhs=connections[j].apply_map(lambda f:shift_parameter(f,i))*connections[i]
            rhs=connections[i].apply_map(lambda f:shift_parameter(f,j))*connections[j]
            flat.append(lhs==rhs)
    if not all(flat):raise ArithmeticError('induced five-state quotient connection is not flat')
    actual_keep=[0,1,2,4]
    if any(M[i,3] for M in connections for i in actual_keep):raise ArithmeticError('actual four-function source chart is not invariant')
    actual_connections=[M.matrix_from_rows_and_columns(actual_keep,actual_keep) for M in connections]
    report=dict(knot='8_11',original_tensor_coordinates=[0,4],first_axis_quotient_dimension=5,actual_invariant_quotient_dimension=4,actual_invariant_basis_indices=actual_keep,exact_original_weighted_source_transport_rows=len(records),formal_parameters=['v','N','X1','X2','X3'],all_0_to_4_corrections_retained=True,exact_quotient_flatness_checks=flat,color_transport_retains_original_scale=True,finite_boundary_state_identification_proved=False,fixed_Ahat_target_zero_checked=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,connections=connections,actual_invariant_connections=actual_connections,actual_invariant_basis_indices=actual_keep,records=records,source_diagonal=rho0,source_cross=cross,top_diagonal=rho4,lower_basis=basis[:2],upper_basis=basis[2:],report=report),str(OUT/'component4_quotient_formal.sobj'))
    (OUT/'component4_quotient_formal.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
