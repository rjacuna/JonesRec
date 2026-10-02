"""Original0/1/2/3 source restriction and exact first-axis quotient.

Retain every cross entry into coordinate3 and all first-axis correction
fluxes. Rational quotient dimension8 is not the full16 source tensor.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT

def main():
    start=time.perf_counter();network=load(str(OUT/'network_flat_state.sobj'));scalar=load(str(OUT/'axis1_quotient_formal.sobj'))
    P=PolynomialRing(QQ,names=('v','N','X2','X3'));K=P.fraction_field();v,N,Y,Z=map(K,P.gens())
    R=PolynomialRing(K,'X1');X=R.gen();L=R.fraction_field()
    def square(f):
        def pol(p):
            out=R(0)
            for (a,b,c,d,e),z in p.dict().items():
                if c%2 or d%2 or e%2:raise ArithmeticError('odd incident source exponent')
                out+=QQ(z)*v**a*N**b*X**(c//2)*Y**(d//2)*Z**(e//2)
            return out
        return L(pol(f.numerator()))/pol(f.denominator())
    def no_first(f):
        if not f:return K(0)
        if f.numerator().degree() or f.denominator().degree():raise ArithmeticError('relative source matrix depends on first index')
        return K(f.numerator()[0])/f.denominator()[0]
    rho=square(network['scalar_index_ratios'][0]*network['transports'][0][0,0])
    basis=[L(1),L(1)/(X-1/(v**4*N**2))]
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    def delta(f):return rho*shift(f)-f
    first=network['transports'][0]
    for s in range(4):
        if square(first[s,s]/first[0,0])!=1:raise ArithmeticError('coordinate first-axis diagonal differs')
        if any(first[s,t] for t in range(4) if s!=t):raise ArithmeticError('unretained first-axis inblock cross entry')
    blocks=[];records=[];relative=[]
    for direction in [1,2]:
        actual=network['transports'][direction]
        rel=matrix(K,4,4,lambda s,t:no_first(square(actual[s,t]/actual[0,0])))
        def small(f):return K(f.numerator()(v,N,Y,Z))/f.denominator()(v,N,Y,Z)
        M=scalar['transports'][direction-1].apply_map(small).change_ring(K)
        def fp(p):return R([small(z) for z in p.list()])
        flux=vector(L,[L(fp(f.numerator()))/fp(f.denominator()) for f in scalar['correction_fluxes'][direction-1]])
        block=matrix(K,8,8)
        for s in range(4):
            for t in range(4):
                if not rel[s,t]:continue
                for i in range(2):
                    for j in range(2):block[2*s+i,2*t+j]=rel[s,t]*M[i,j]
                    source=square(network['scalar_index_ratios'][direction]*actual[s,t])*basis[i]
                    corrected=rel[s,t]*flux[i]
                    remainder=sum((L(rel[s,t]*M[i,j])*basis[j] for j in range(2)),L(0))
                    if source!=delta(corrected)+remainder:raise ArithmeticError('original coordinate3 source quotient replay failed')
                    records.append(dict(direction=direction+1,original_source_coordinate=s,original_target_coordinate=t,basis_index=i,source=source,correction_flux=corrected,remainder=remainder,exact_identity=True))
        blocks.append(block);relative.append(rel)
    color=network['transports'][3]
    relative_color=matrix(K,4,4,lambda s,t:no_first(square(color[s,t]/color[0,0])))
    report=dict(knot='8_11',original_tensor_coordinates=[0,1,2,3],first_axis_quotient_dimension=8,exact_original_source_row_identities=len(records),all_cross_into_coordinate3_retained=True,first_axis_common_diagonal_checked=True,color_relative_block_independent_X1=True,formal_parameters=['v','N','X1','X2','X3'],original_coordinate3_can_survive_k3_upper_face=True,actual_cancelled_upper_source_flux_guard_proved=False,fixed_Ahat_target_checked=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,first_axis_ratio=rho,quotient_basis=basis,blocks=blocks,relative_index_blocks=relative,relative_color_block=relative_color,records=records,source_network_artifact='network_flat_state.sobj',report=report),str(OUT/'component3_cut_quotient.sobj'))
    (OUT/'component3_cut_quotient.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)

if __name__=='__main__':main()
