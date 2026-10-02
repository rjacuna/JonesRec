"""Exact separable color readout for the actual middle-top vertex.

The fixed Ahat target stays linear in its original fourteen coefficients.
Coordinate2 readout is a sum of rank-one two-index products.  This proves
small source identities and supplies search inputs, not target zero.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save
from certificate_811_local import OUT


def main():
    start=time.perf_counter();network=load(str(OUT/'network_flat_state.sobj'))
    P=PolynomialRing(QQ,names=('v','N'));K=P.fraction_field();v,N=map(K,P.gens())
    R=PolynomialRing(K,'X');X=R.gen();L=R.fraction_field()
    B=PolynomialRing(QQ,names=('v','N','X2','X3'));H=B.fraction_field();w,m,X2,X3=map(H,B.gens())
    def square(f):
        def poly(p):
            out=B(0)
            for (a,b,c,d,e),z in p.dict().items():
                if c or d%2 or e%2:raise ArithmeticError('color source has unexpected incident exponents')
                out+=QQ(z)*B.gen(0)**a*B.gen(1)**b*B.gen(2)**(d//2)*B.gen(3)**(e//2)
            return out
        return H(poly(f.numerator()))/poly(f.denominator())
    d=square(network['transports'][3][2,2]);cross=square(network['transports'][3][0,2])
    alpha=w**4*m**2;g2=(1-alpha*X2)/(alpha-X2);g3=(1-alpha*X3)/(alpha-X3)
    C=d/(g2*g3)
    if any(C.numerator().degree(B.gen(i)) or C.denominator().degree(B.gen(i)) for i in [2,3]):
        raise ArithmeticError('actual top color transport does not separate')
    if cross!=1:raise ArithmeticError('middle-top actual color cross is not1')
    const=K(C.numerator()(v,N,K(0),K(0)))/C.denominator()(v,N,K(0),K(0))
    def alpha_at(i):return v**(2*i)*N**2
    products=[L(1)];prefactors=[K(1)]
    for ell in range(1,14):
        products.append(products[-1]*(1-alpha_at(ell+1)*X)/(alpha_at(ell+1)-X))
        prefactors.append(prefactors[-1]*K(const.numerator()(v,N*v**(ell-1)))/const.denominator()(v,N*v**(ell-1)))
    fr=L(1);records=[]
    for r in range(14):
        if r:fr*=L(alpha_at(r)-X)/(alpha_at(r+1)*X-1)
        for ell in range(r):
            num=R((-1)**ell)*(alpha_at(1)-X);den=R(1)
            for i in range(ell+2,r+1):num*=alpha_at(i)-X
            for i in range(ell+2,r+2):den*=alpha_at(i)*X-1
            original=fr*products[ell]
            if original.numerator()*den!=num*original.denominator():
                raise ArithmeticError('rank-one color source clearing identity failed')
            records.append(dict(color=r,branch=ell,color_prefactor=prefactors[ell],
                original_factor=original,cleared_numerator=num,cleared_denominator=den,
                negative_pole_indices=list(range(ell+2,r+2)),exact_cleared_identity=True))
    report=dict(knot='8_11',component=2,actual_color_cross02_equals1=True,
        actual_color_top22_separable_verified=True,color_columns=14,separable_branches=len(records),
        exact_branch_cleared_polynomial_checks=len(records),
        fixed_target_structure='sum_r a_r gamma_r sum_l<r G_l (c_r(X2)f_r(X2)g_l(X2)) (f_r(X3)g_l(X3))',
        first_axis_coefficients_artifact='axis1_source_reduction_formal_colors14.sobj',
        retained_branch_pole_warning='c_r(X2) may expose positive-N poles cancelled by unmodified f_r; include them',
        fixed_Ahat_zero_checked=False,full16_state_flux_found=False,boundaries_certified=False,
        ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,diagonal_color_constant=const,diagonal_source=d,offdiagonal_source=cross,
              diagonal_one_index_products=products,prefactors=prefactors,branches=records,report=report),
         str(OUT/'component2_color_separable.sobj'))
    (OUT/'component2_color_separable.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
