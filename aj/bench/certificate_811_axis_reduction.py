"""Source pole-orbit reduction of the fixed operator's first scalar axis.

Each color-shift basis element is reduced independently. Consequently the
result is a circuit linear in the original stored Ahat coefficients, with
no reconstruction of its flux constants. Only the first summation axis is
eliminated here; its two-dimensional remainder is not assumed zero.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,save
from certificate_811_local import OUT


def reduce_first_axis(f,rho,v,N,X2,highest_pole):
    """Exact orbit/infinity reduction, with a two-coordinate remainder.

    The caller supplies a justified finite list of moving pole orbits.
    Additional poles are refused, not discarded. Every returned identity
    is independently substituted into the original scalar connection.
    """
    L=f.parent();R=L.ring();X1=R.gen();K=R.base_ring();p2=1/(v**4*N**2)
    def shift(x):return L(x.numerator()(v**2*X1))/x.denominator()(v**2*X1)
    def difference(b):return rho*shift(b)-b
    t=f;b=L(0);steps=[]
    for j in range(highest_pole,2,-1):
        beta=1/(v**(2*j)*N**2)
        if not t.denominator()(beta):
            quotient,remainder=t.denominator().quo_rem(X1-beta)
            if remainder or not quotient(beta):raise ArithmeticError('non-simple source pole')
            residue=t.numerator()(beta)/quotient(beta)
        else:residue=K(0)
        if not residue:continue
        connection=rho.numerator()(beta)/rho.denominator()(beta)
        C=v**2*residue/connection
        piece=L(C)/(X1-v**2*beta)-C/(v**2*N**2-v**2*beta)
        t-=difference(piece);b+=piece
        if not t.denominator()(beta):raise ArithmeticError('source pole was not eliminated')
        steps.append(dict(kind='moving_pole',pole_orbit_index=j,coefficient=C,
                          flux_pole=v**2*beta,normalizing_point=v**2*N**2))
    # The leading coefficient of rho at infinity is X2. Normalize every
    # polynomial flux at v²N² too, preserving the missing N² pole.
    while t.numerator().degree()>t.denominator().degree():
        degree=t.numerator().degree()-t.denominator().degree()
        leading=t.numerator().leading_coefficient()/t.denominator().leading_coefficient()
        C=leading/(X2*v**(2*degree)-1)
        piece=L(C*(X1-v**2*N**2)*X1**(degree-1))
        t-=difference(piece);b+=piece
        steps.append(dict(kind='infinity',degree=degree,coefficient=C))
    if t.denominator().degree()>1:raise ArithmeticError('first-axis remainder is not two-dimensional')
    if t.denominator().degree()==1 and t.denominator()(p2):
        raise ArithmeticError('unexpected first-axis remainder pole')
    c0=t.numerator().leading_coefficient()/t.denominator().leading_coefficient() if\
        t.numerator().degree()==t.denominator().degree() else K(0)
    c1=(t-c0).numerator()(p2)/((t-c0).denominator().quo_rem(X1-p2)[0](p2)) if t!=c0 else K(0)
    if t!=c0+L(c1)/(X1-p2):raise ArithmeticError('first-axis remainder chart failed')
    if f!=difference(b)+t:raise ArithmeticError('independent source basis reduction failed')
    return dict(source_basis=f,flux=b,remainder=[c0,c1],steps=steps)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--colors',type=int,default=14)
    ap.add_argument('--formal',action='store_true')
    ap.add_argument('--prime',type=int,default=1000003)
    ap.add_argument('--v',type=int,default=2)
    ap.add_argument('--N',type=int,default=3)
    args=ap.parse_args();start=time.perf_counter()
    if args.formal:
        B=PolynomialRing(QQ,names=('v','N','X2'));K=B.fraction_field();v,N,X2=map(K,B.gens())
    else:
        F=GF(args.prime);B=PolynomialRing(F,'X2');K=B.fraction_field()
        X2=K(B.gen());v=K(args.v);N=K(args.N)
    R=PolynomialRing(K,'X1');X1=R.gen();L=R.fraction_field()
    rho=L(v**2*N**2*X1*(v**2*X1*X2-1))/((X1-N**2)*(v**4*N**2*X1-1))
    p2=1/(v**4*N**2)
    def shift(f):
        f=L(f);return L(f.numerator()(v**2*X1))/f.denominator()(v**2*X1)
    def difference(b):return rho*shift(b)-b
    f=L(1);records=[]
    for color in range(args.colors):
        if color:f*=L(v**(2*color)*N**2-X1)/(v**(2*color+2)*N**2*X1-1)
        record=reduce_first_axis(f,rho,v,N,X2,color+1);record['color']=color
        records.append(record)
        print(json.dumps(dict(phase='source_basis_reduced',color=color,orbit_steps=len(record['steps']),
                              flux_numerator_degree=int(record['flux'].numerator().degree()),
                              flux_denominator_degree=int(record['flux'].denominator().degree()),
                              seconds=time.perf_counter()-start)),flush=True)
    report=dict(knot='8_11',scalar_component=0,eliminated_axis='k1',formal_characteristic_zero=args.formal,
                colors=args.colors,source_basis_identity='f_r=delta_1(b_r)+c_r0+c_r1/(X1-1/(v^4N^2))',
                full_color_basis='scalar_prefactor_r*f_r(X1)*f_r(X2)*f_r(X3)',
                remainder_dimension=2,exact_independent_rational_replays=len(records),
                fixed_operator_sha256=hashlib.sha256((ROOT/'out/qholo/8_11_ahat.json').read_bytes()).hexdigest(),
                fixed_target_circuit='sum_r Ahat_r(v^-2,N^-2)*scalar_prefactor_r*f_r(X2)*f_r(X3)*identity_r',
                target_remainder_zero_proved=False,second_third_axes_eliminated=False,
                divisions=['v,N nonzero','rho(beta_j) nonzero on generic chart',
                           'v^2*N^2-v^2*beta_j nonzero','moving color poles'],
                support_regularization_proved=False,boundaries_certified=False,ann_all_proved=False,
                seconds=time.perf_counter()-start)
    stem=f'axis1_source_reduction_{"formal" if args.formal else "modular"}_colors{args.colors}'
    save(dict(field=K,ratio=rho,source_reductions=records,remainder_basis=[L(1),1/(X1-p2)],
              report=report),str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
