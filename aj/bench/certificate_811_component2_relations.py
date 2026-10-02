"""Exact homogeneous second-axis flux relations and corrected16-state chart.

The earlier18-state chart was ambient, with two explicit divergence
relations still retained.  Project them out with correction fluxes; never
interpret an ambient residue as a nonexistence certificate.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT


def main():
    start=time.perf_counter();old=load(str(OUT/'component2_third_chart.sobj'))
    P=PolynomialRing(QQ,names=('v','N','X3'));K=P.fraction_field();v,N,Y=map(K,P.gens())
    R=PolynomialRing(K,'X2');X=R.gen();L=R.fraction_field();x0=v**2*N**2;s=1/v**2
    M=old['second_axis_coupled_connection'];top=M.submatrix(2,2,2,2)
    def at(f,a):return f.numerator()(a)/f.denominator()(a)
    def infinity(f):
        if f.numerator().degree()>f.denominator().degree():raise ArithmeticError('unexpected polynomial connection')
        return f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if f and \
            f.numerator().degree()==f.denominator().degree() else K(0)
    Mi=top.apply_map(infinity).change_ring(K);I=matrix.identity(K,2)
    if Mi**2!=matrix(K,2,2):raise ArithmeticError('actual infinity connection no longer nilpotent')
    S2=top.apply_map(lambda f:at(f*(X-s)**2,s)).change_ring(K)
    S1=top.apply_map(lambda f:at((f*(X-s)**2).derivative(),s)).change_ring(K)
    if top.apply_map(lambda f:at(f,K(0))).change_ring(K)!=v**2*I:
        raise ArithmeticError('actual top zero resonance mismatch')
    relation=matrix(K,2,18);records=[]
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    def difference(b):return b.apply_map(shift)*M-b
    basis=old['chart_basis']
    def restore(row):return sum((L(c)*b for c,b in zip(row,basis)),vector(L,4))
    for j in range(2):
        C=vector(K,[int(i==j) for i in range(2)])
        const=C*(I-Mi)/x0;self1=(1-1/x0)*C*S1-v**2*C*S2;self2=(1-1/x0)*C*S2
        row=vector(K,18)
        for i in range(2):row[8+i]=const[i];row[12+i]=self1[i];row[14+i]=self2[i]
        flux=vector(L,[L(0),L(0),L(C[0]),L(C[1])])*(L(1)/X-1/x0)
        if difference(flux)!=restore(row):raise ArithmeticError('homogeneous divergence relation replay failed')
        relation.set_row(j,row);records.append(dict(row=row,flux=flux,source=difference(flux),exact_identity=True))
    select=matrix(K,18,2)
    select[8,0]=K(1);select[9,1]=K(1)
    inverse=x0*(I-Mi).inverse();projector=matrix.identity(K,18)-select*inverse*relation
    if projector**2!=projector or any(projector.column(i) for i in [8,9]):
        raise ArithmeticError('canonical chart projection failed')
    kept=list(range(8))+list(range(10,18));embed=matrix(K,16,18)
    for i,j in enumerate(kept):embed[i,j]=K(1)
    original=old['third_axis_chart_connection'];new=embed*original*projector*embed.transpose()
    newbasis=[basis[i] for i in kept];newrecords=[]
    for i,index in enumerate(kept):
        before=original.row(index);C=vector(K,[before[8],before[9]])*inverse
        extra=vector(L,[L(0),L(0),L(C[0]),L(C[1])])*(L(1)/X-1/x0)
        oldrec=old['third_axis_flux_records'][index];flux=oldrec['correction_flux']+extra
        rebuilt=sum((L(c)*b for c,b in zip(new.row(i),newbasis)),vector(L,4))
        if oldrec['source']!=difference(flux)+rebuilt:
            raise ArithmeticError('corrected original third-axis row replay failed')
        newrecords.append(dict(basis_index=i,old_basis_index=index,source=oldrec['source'],
            correction_flux=flux,remainder=new.row(i),exact_identity=True))
    report=dict(knot='8_11',components=[0,2],formal_parameters=['v','N','X2','X3'],
        exact_homogeneous_second_axis_flux_relations=2,exact_corrected_third_axis_rows=16,
        original_ambient_dimension=18,corrected_chart_dimension=16,actual_rank_established=False,
        retained_zero_orbit_top_basis=True,all_relation_fluxes_upper_normalized=True,
        fixed_Ahat_characteristic_zero_checked=False,lean_kernel_checked=False,
        full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,
        seconds=time.perf_counter()-start)
    save(dict(field=K,second_axis_connection=M,homogeneous_relation_rows=relation,
        homogeneous_relation_records=records,constant_inverse=inverse,projector=projector,
        kept_indices=kept,chart_basis=newbasis,third_axis_connection=new,third_axis_flux_records=newrecords,
        original_chart_artifact='component2_third_chart.sobj',report=report),
        str(OUT/'component2_corrected_chart.sobj'))
    (OUT/'component2_corrected_chart.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
