"""Actual coupled third-index transport after the middle-top source cut.

Keep the top component's resonant zero-pole basis rather than dividing by
its zero zero-orbit map.  Every row has an original coupled second-axis
flux identity.  This is a finite local chart, not a fixed-target proof.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT


def main():
    start=time.perf_counter();cut=load(str(OUT/'component2_cut_quotient.sobj'))
    P=PolynomialRing(QQ,names=('v','N','X3'));K=P.fraction_field();v,N,X3=map(K,P.gens())
    R=PolynomialRing(K,'X2');X=R.gen();L=R.fraction_field()
    def embed(f):return L(f.numerator()(v,N,X,X3))/f.denominator()(v,N,X,X3)
    M=cut['blocks'][0].apply_map(embed).change_ring(L)
    T=cut['blocks'][1].apply_map(embed).change_ring(L)
    p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
    basic=[L(1),1/(X-p),1/(X-s),1/(X-s)**2]
    top=basic+[1/X]
    basis=[]
    for source_state,polys in [(0,basic),(2,top)]:
        for q in polys:
            for j in range(2):
                row=vector(L,4);row[source_state+j]=q;basis.append(row)
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    def difference(b):return b.apply_map(shift)*M-b
    def at(f,a):return f.numerator()(a)/f.denominator()(a)
    def simple(f,a):
        if f.denominator()(a):return K(0)
        div,rem=f.denominator().quo_rem(X-a)
        if rem or not div(a):raise ArithmeticError('chart has unrecorded repeated pole')
        return f.numerator()(a)/div(a)
    def coeffs(f,allow_zero):
        if not f:return [K(0)]*(5 if allow_zero else 4)
        if f.numerator().degree()>f.denominator().degree():raise ArithmeticError('chart has unrecorded infinity degree')
        const=f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if \
            f.numerator().degree()==f.denominator().degree() else K(0)
        cp=simple(f,p);cs2=at(f*(X-s)**2,s);cs1=at((f*(X-s)**2).derivative(),s)
        row=[const,cp,cs1,cs2]
        if allow_zero:row.append(simple(f,K(0)))
        restored=sum((L(c)*q for c,q in zip(row,top if allow_zero else basic)),L(0))
        if restored!=f:raise ArithmeticError('coupled chart has an unrecorded pole')
        return row
    def decode(row):
        out=[]
        for state,allow_zero in [(0,False),(2,True)]:
            columns=[coeffs(row[state+j],allow_zero) for j in range(2)]
            out.extend([columns[j][i] for i in range(5 if allow_zero else 4) for j in range(2)])
        return vector(K,out)
    def restore(row):return sum((L(c)*q for c,q in zip(row,basis)),vector(L,4))
    zero=[]
    for j in range(2):
        C=vector(L,[int(i==j) for i in range(4)])
        flux=-C*(L(1)/X-1/x0);remainder=C/X-difference(flux)
        decoded=decode(remainder)
        if C/X!=difference(flux)+restore(decoded):raise ArithmeticError('coupled zero-source flux identity failed')
        zero.append(dict(flux=flux,remainder=decoded))
    # The scalar firststate diagonal and its cross entry are affine in1/X.
    scalar=T[0,0];cross=T[0,2]
    def split(f):
        b=simple(f,K(0));a=f-L(b)/X
        if a.numerator().degree() or a.denominator().degree():raise ArithmeticError('third source coefficient is not affine in1/X2')
        return at(a,K(0)),b
    a,b=split(scalar);c,d=split(cross);connection=matrix(K,18,18);records=[]
    for i,source_basis in enumerate(basis):
        original=source_basis*T
        if i<8:
            group,j=divmod(i,2);unit=vector(K,[int(t==i) for t in range(18)])
            z=zero[j]['remainder'];f=zero[j]['flux']
            if group==0:inv=z;flux=f
            elif group==1:inv=(unit-z)/p;flux=-f/p
            elif group==2:inv=(unit-z)/s;flux=-f/s
            else:
                selfunit=vector(K,[int(t==4+j) for t in range(18)])
                inv=z/s**2-selfunit/s**2+unit/s;flux=f/s**2
            explicit_cross=vector(L,4);explicit_cross[2+j]=source_basis[j]*cross
            row=a*unit+b*inv+decode(explicit_cross);flux=b*flux
        else:row=decode(original);flux=vector(L,4)
        if original!=difference(flux)+restore(row):raise ArithmeticError('actual third-axis coupled chart row failed')
        connection.set_row(i,row);records.append(dict(basis_index=i,source=original,correction_flux=flux,remainder=row))
    report=dict(knot='8_11',components=[0,2],ambient_third_chart_dimension=18,
        scalar_chart_dimension=8,top_chart_dimension=10,top_zero_pole_retained=True,
        exact_coupled_zero_source_flux_identities=2,exact_original_third_axis_row_replays=18,
        third_top_block_scalar_independent_X2=True,formal_characteristic_zero=True,
        fixed_Ahat_zero_checked=False,source_chart_induction_kernel_proved=False,
        full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,
        seconds=time.perf_counter()-start)
    save(dict(field=K,second_axis_coupled_connection=M,third_axis_original_connection=T,
              third_axis_chart_connection=connection,chart_basis=basis,zero_flux_records=zero,
              third_axis_flux_records=records,report=report),str(OUT/'component2_third_chart.sobj'))
    (OUT/'component2_third_chart.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
