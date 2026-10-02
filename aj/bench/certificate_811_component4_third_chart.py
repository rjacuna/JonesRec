"""Actual0/4 second-quotient third/color transports and linear relations.

Retain the20 source chart rows and returned second-axis corrections.
Three exact linear-flux relations project to17 coordinates. A symbolic
fiber can discover the chart; formal mode independently checks its small
universal equations over characteristic zero. No AnnAll is claimed.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_component4_second import reduce_matrix

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--formal',action='store_true');args=ap.parse_args();start=time.perf_counter();source=load(str(OUT/'component4_quotient_formal.sobj'))
    if args.formal:
        B=PolynomialRing(QQ,names=('v','N','X3'));K=B.fraction_field();v,N,Z=map(K,B.gens())
    else:
        F=GF(1000003);B=PolynomialRing(F,'X3');K=B.fraction_field();Z=K(B.gen());v=K(2);N=K(3)
    R=PolynomialRing(K,'X2');Y=R.gen();L=R.fraction_field();p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
    def embed(f):
        def pol(a):return sum((K(c)*v**aa*N**bb*Y**cc*Z**dd for (aa,bb,cc,dd),c in a.dict().items()),R(0))
        return L(pol(f.numerator()))/pol(f.denominator())
    M2,M3,Mn=[a.apply_map(embed).change_ring(L) for a in source['connections']]
    basis=[L(1),L(1)/(Y-p),L(1)/(Y-s),L(1)/(Y-s)**2]
    rho=Y*(Y-x0)*(v**2*Y*Z-1)/(Z*(Y-N**2)*(v**2*Y-1)**2)
    if any(M2[i,j]!=(rho if i==j else 0) for i in range(2,5) for j in range(2,5)):raise ArithmeticError('actual quotient top scalar law differs')
    connections=[];records=[]
    for direction,M in [('k3',M3),('color',Mn)]:
        rows=[]
        for g,b in enumerate(basis):
            if direction=='color' and g==1:b=L(1)/(Y-p/v**2)
            for state in range(5):
                src=vector(L,[b*M[state,j] for j in range(5)]);rec=reduce_matrix(src,M2,v,N,3)
                coeff=sum((list(a) for a in rec['coefficients']),[]);rows.append(coeff);records.append(dict(direction=direction,basis_group=g,source_state=state,source=src,flux=rec['flux'],remainder=rec['remainder'],coefficients=coeff,exact_identity=True))
        connections.append(matrix(K,rows));print(json.dumps(dict(phase='actual0_4_second_quotient_transport',direction=direction,rows=len(rows),seconds=time.perf_counter()-start)),flush=True)
    def shift(f):return L(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    Pi=matrix.identity(K,20);relations=[]
    for state in range(2,5):
        b=vector(L,5);b[state]=Y-x0;d=b.apply_map(shift)*M2-b
        coeff=vector(K,20)
        for j,f in enumerate(d):
            const=f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if f and f.numerator().degree()==f.denominator().degree() else K(0)
            coeff[j]=const
            # d has only self1/self2 poles and no base.
            coeff[10+j]=(f*(Y-s)**2).derivative().numerator()(s)/(f*(Y-s)**2).derivative().denominator()(s)
            coeff[15+j]=(f*(Y-s)**2).numerator()(s)/(f*(Y-s)**2).denominator()(s)
        if coeff[state]!=s*(2-1/Z):raise ArithmeticError('top linearflux constant regularization differs')
        rebuilt=vector(L,[coeff[j]+coeff[5+j]/(Y-p)+coeff[10+j]/(Y-s)+coeff[15+j]/(Y-s)**2 for j in range(5)])
        if d!=rebuilt:raise ArithmeticError('linearflux independent relation replay failed')
        Pi[state,:]-=matrix(K,1,20,list(coeff/coeff[state]))
        relations.append(dict(original_top_state=state,flux=b,coefficients=coeff,removed_constant=state,division_guard=2*Z-1,exact_identity=True))
    if Pi*Pi!=Pi:raise ArithmeticError('source quotient projector is not idempotent')
    keep=[0,1]+list(range(5,20));corrected=[(M*Pi).matrix_from_rows_and_columns(keep,keep) for M in connections]
    actual_keep=[i for i,a in enumerate(keep) if a%5!=3]
    excluded=[i for i in range(17) if i not in actual_keep]
    if any(M[i,j] for M in corrected for i in actual_keep for j in excluded):raise ArithmeticError('actual14-function chart is not invariant')
    actual_connections=[M.matrix_from_rows_and_columns(actual_keep,actual_keep) for M in corrected]
    report=dict(knot='8_11',original_tensor_coordinates=[0,4],formal_characteristic_zero=args.formal,second_axis_ambient_dimension=20,corrected_quotient_dimension=17,actual_invariant_quotient_dimension=14,exact_original_second_transport_rows=len(records),exact_homogeneous_linear_flux_relations=len(relations),projector_idempotent=True,division_guard='2*X3-1 (Nat-regular dominant exponent)',formal_indices=['X2','X3'],fixed_Ahat_quotient_target_checked=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    stem='component4_third_chart_'+('formal' if args.formal else 'fiber')
    save(dict(field=K,second_connection=M2,ambient_connections=connections,connections=corrected,actual_invariant_connections=actual_connections,actual_invariant_indices=actual_keep,records=records,projector=Pi,kept_indices=keep,relations=relations,report=report),str(OUT/(stem+'.sobj')));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
