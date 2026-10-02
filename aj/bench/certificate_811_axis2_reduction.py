"""Second-axis matrix pole reduction with first-axis flux provenance.

Leaves the fixed operator's coefficients untouched. Every source color
column is reduced, retaining all self-orbit/base-pole remainders and
explicit matrix fluxes. No remainder is asserted to vanish.
"""
import argparse
import json
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector,lcm
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--colors',type=int,default=4)
    ap.add_argument('--source-colors',type=int,
                    help='load a larger existing first-axis artifact and reduce only the requested prefix')
    ap.add_argument('--scale-third',action='store_true',
                    help='carry f_r(X3) early to cancel source zeros against connection poles')
    args=ap.parse_args();start=time.perf_counter()
    source_colors=args.source_colors or args.colors
    src=load(str(OUT/f'axis1_source_reduction_formal_colors{source_colors}.sobj'))
    quotient=load(str(OUT/'axis1_quotient_formal.sobj'))
    B=PolynomialRing(QQ,names=('v','N','X3'));K=B.fraction_field();v,N,X3=map(K,B.gens())
    R=PolynomialRing(K,'X2');X2=R.gen();L=R.fraction_field()
    def embed(f,images):return L(f.numerator()(*images))/f.denominator()(*images)
    M=quotient['transports'][0].apply_map(lambda f:embed(f,[v,N,X2,X3])).change_ring(L)
    def shift(f):return L(f.numerator()(v**2*X2))/f.denominator()(v**2*X2)
    def difference(b):return b.apply_map(shift)*M-b
    fr=L(1);fr3=K(1);records=[];base=1/(v**4*N**2);self_pole=1/v**2
    allowed=(X2-base)*(X2-self_pole)**2
    for color,record in enumerate(src['source_reductions'][:args.colors]):
        if color:
            fr*=L(v**(2*color)*N**2-X2)/(v**(2*color+2)*N**2*X2-1)
            fr3*=(v**(2*color)*N**2-X3)/(v**(2*color+2)*N**2*X3-1)
        source=vector(L,[embed(c,[v,N,X2])*fr*(fr3 if args.scale_third else 1)
                         for c in record['remainder']])
        t=source;b=vector(L,2);steps=[]
        for j in range(color+1,2,-1):
            beta=1/(v**(2*j)*N**2);residue=[]
            for f in t:
                if f.denominator()(beta):residue.append(K(0));continue
                q,rem=f.denominator().quo_rem(X2-beta)
                if rem or not q(beta):raise ArithmeticError('unexpected multiple moving pole')
                residue.append(f.numerator()(beta)/q(beta))
            if not any(residue):continue
            evaluated=M.apply_map(lambda f:f.numerator()(beta)/f.denominator()(beta)).change_ring(K)
            C=v**2*vector(K,residue)*evaluated.inverse()
            piece=vector(L,[c*(L(1)/(X2-v**2*beta)-1/(v**2*N**2-v**2*beta)) for c in C])
            t-=difference(piece);b+=piece
            if any(not f.denominator()(beta) for f in t):raise ArithmeticError('matrix pole not removed')
            steps.append(dict(pole_orbit_index=j,coefficients=C,flux_pole=v**2*beta))
        for f in t:
            if allowed.quo_rem(f.denominator())[1]:raise ArithmeticError('unrecorded second-axis remainder pole')
            if f.numerator().degree()>f.denominator().degree():raise ArithmeticError('second-axis infinity remainder')
        if source!=difference(b)+t:raise ArithmeticError('independent second-axis flux replay failed')
        records.append(dict(color=color,source_basis=source,flux=b,remainder=t,steps=steps))
        print(json.dumps(dict(phase='matrix_source_basis_reduced',color=color,orbit_steps=len(steps),
                              remainder_denominator_degrees=[int(f.denominator().degree()) for f in t],
                              seconds=time.perf_counter()-start)),flush=True)
    report=dict(knot='8_11',scalar_component=0,formal_characteristic_zero=True,
                colors=args.colors,exact_independent_matrix_replays=len(records),
                first_axis_source_artifact=f'axis1_source_reduction_formal_colors{source_colors}.sobj',
                third_source_factor_included=args.scale_third,
                quotient_transport_artifact='axis1_quotient_formal.sobj',
                remaining_poles=['X2=1/(v^4*N^2), order<=1','X2=1/v^2, order<=2'],
                remaining_dimension_upper_bound=8,third_axis_eliminated=False,
                target_remainder_zero_proved=False,support_regularization_proved=False,
                boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    stem=f'axis2_source_reduction_formal_{"scaled_" if args.scale_third else ""}colors{args.colors}'
    save(dict(field=K,matrix_connection=M,source_reductions=records,report=report),str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
