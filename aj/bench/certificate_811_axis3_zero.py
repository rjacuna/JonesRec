"""Universal zero-orbit residual flux for the third scalar quotient.

For arbitrary row C, B=C*(1/X3-1/(v²N²)) has a completely explicit
partial-fraction divergence. The zero-pole condition is C*(M3(0)/v²-I)=0.
No fixed Ahat coefficient condition is assumed here.
"""
import argparse,json
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--component',type=int,choices=[0,2],default=0)
    ap.add_argument('--corrected',action='store_true',help='retain returned homogeneous second-axis flux relations in component2')
    args=ap.parse_args();start=time.perf_counter()
    if args.corrected and args.component!=2:ap.error('--corrected requires --component 2')
    if args.component==0:
        r=load(str(OUT/'axis3_connection_formal.sobj'));original=r['third_axis_connection'];stem='axis3_zero_orbit_formal'
    elif args.corrected:
        r=load(str(OUT/'component2_corrected_chart.sobj'));original=r['third_axis_connection'];stem='component2_corrected_zero_orbit_formal'
    else:
        r=load(str(OUT/'component2_third_chart.sobj'));original=r['third_axis_chart_connection'];stem='component2_zero_orbit_formal'
    dimension=original.nrows()
    B=PolynomialRing(QQ,names=('v','N'));K=B.fraction_field();v,N=map(K,B.gens())
    R=PolynomialRing(K,'X3');X=R.gen();L=R.fraction_field()
    M=original.apply_map(lambda f:L(f.numerator()(v,N,X))/f.denominator()(v,N,X)).change_ring(L)
    def value(f,a):return f.numerator()(a)/f.denominator()(a)
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    def residue(f,a):
        if f.denominator()(a):return K(0)
        d,rem=f.denominator().quo_rem(X-a)
        if rem or not d(a):raise ArithmeticError('unexpected third-axis pole order')
        return f.numerator()(a)/d(a)
    p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2;I=matrix.identity(K,dimension)
    M0=M.apply_map(lambda f:value(f,K(0))).change_ring(K)
    Rp=M.apply_map(lambda f:residue(f,p)).change_ring(K)
    Rn=M.apply_map(lambda f:residue(f,N**2)).change_ring(K)
    S2=M.apply_map(lambda f:value(f*(X-s)**2,s)).change_ring(K)
    S1=M.apply_map(lambda f:value((f*(X-s)**2).derivative(),s)).change_ring(K)
    decomposition=Rp.change_ring(L)/(X-p)+Rn.change_ring(L)/(X-N**2)+\
        S1.change_ring(L)/(X-s)+S2.change_ring(L)/(X-s)**2
    if M!=decomposition:raise ArithmeticError('third connection partial fractions failed')
    Z=M0/v**2-I
    maps=[I/x0,(1/(v**2*p)-1/x0)*Rp,
          (1/(v**2*s)-1/x0)*S1-S2/(v**2*s**2),
          (1/(v**2*s)-1/x0)*S2]
    records=[]
    for coordinate in range(dimension):
        C=vector(K,[K(int(i==coordinate)) for i in range(dimension)])
        b=C.change_ring(L)*(L(1)/X-1/x0)
        rhs=(C*Z).change_ring(L)/X+(C*maps[0]).change_ring(L)+\
            (C*maps[1]).change_ring(L)/(X-p)+(C*maps[2]).change_ring(L)/(X-s)+\
            (C*maps[3]).change_ring(L)/(X-s)**2
        if b.apply_map(shift)*M-b!=rhs:raise ArithmeticError('universal zero-orbit identity failed')
        records.append(dict(coordinate=coordinate,flux=b,zero_pole_coefficients=C*Z,
                            residual_coefficients=[C*A for A in maps]))
    report=dict(knot='8_11',scalar_component=args.component,parameters_formal=['v','N'],ambient_dimension=dimension,
                exact_universal_vector_flux_identities=dimension,exact_coordinate_identities=dimension**2,
                zero_pole_constraint_rank=int(Z.rank()),admissible_row_space_dimension=dimension-int(Z.rank()),
                fixed_target_conditions_checked=False,char_zero_fixed_Ahat_flux_found=False,
                boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,connection=M,matrix_at_zero=M0,zero_pole_constraint=Z,
              residual_maps=maps,matrix_decomposition=[Rp,Rn,S1,S2],universal_records=records,
              report=report),str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
