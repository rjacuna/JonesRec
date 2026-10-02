"""Third-axis quotient transport with explicit second-axis flux correction.

The eight-coordinate ambient remainder chart retains unreachable or
dependent coordinates. Its dimension is an upper bound, not a claim that
the actual scalar quotient has rank eight.
"""
import json
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT


def main():
    start=time.perf_counter();r=load(str(OUT/'axis1_quotient_formal.sobj'))
    B=PolynomialRing(QQ,names=('v','N','X3'));K=B.fraction_field();v,N,X3=map(K,B.gens())
    R=PolynomialRing(K,'X2');X=R.gen();L=R.fraction_field()
    M=r['transports'][0].apply_map(lambda f:L(f.numerator()(v,N,X,X3))/
                                 f.denominator()(v,N,X,X3)).change_ring(L)
    p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
    def value(f,a):return f.numerator()(a)/f.denominator()(a)
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    def difference(b):return b.apply_map(shift)*M-b
    def residue(f,a):
        if f.denominator()(a):return K(0)
        q,rem=f.denominator().quo_rem(X-a)
        if rem or not q(a):raise ArithmeticError('unexpected chart pole')
        return f.numerator()(a)/q(a)
    def coefficients(t):
        c0=[f.numerator().leading_coefficient()/f.denominator().leading_coefficient()
            if f and f.numerator().degree()==f.denominator().degree() else K(0) for f in t]
        cp=[residue(f,p) for f in t]
        cs2=[value(f*(X-s)**2,s) for f in t]
        cs1=[value((f*(X-s)**2).derivative(),s) for f in t]
        out=vector(K,c0+cp+cs1+cs2)
        restored=sum((vector(L,[out[2*j],out[2*j+1]])*basis for j,basis in
                      enumerate([L(1),1/(X-p),1/(X-s),1/(X-s)**2])),vector(L,2))
        if t!=restored:raise ArithmeticError('zero-orbit quotient chart failed')
        return out
    zeros=[];flux=[];records=[]
    for i in range(2):
        C=vector(L,[L(int(i==j)) for j in range(2)])
        b=-C*(L(1)/X-1/x0);t=C/X-difference(b)
        out=coefficients(t);zeros.append(out);flux.append(b)
        if C/X!=difference(b)+t:raise ArithmeticError('zero-pole source identity failed')
        records.append(dict(source=C/X,flux=b,remainder=t,coefficients=out))
    J=matrix(K,8,8);corrections=[]
    for group in range(4):
        for i in range(2):
            unit=vector(K,[K(int(j==2*group+i)) for j in range(8)])
            z=zeros[i]
            if group==0:row=z;b=flux[i]
            elif group==1:row=(unit-z)/p;b=-flux[i]/p
            elif group==2:row=(unit-z)/s;b=-flux[i]/s
            else:
                self_unit=vector(K,[K(int(j==4+i)) for j in range(8)])
                row=z/s**2-self_unit/s**2+unit/s;b=flux[i]/s**2
            J.set_row(2*group+i,row);corrections.append(b)
    A=v**2*N**2*X3/((X3-N**2)*(v**2*X3-1)**2*(v**4*N**2*X3-1))
    third=A*(v**2*X3*matrix.identity(K,8)-J)
    # Verify every basis rewrite against the original second-axis
    # connection, preserving its correction flux rather than assuming
    # the quotient basis represents actual finite sums.
    basis=[L(1),1/(X-p),1/(X-s),1/(X-s)**2]
    for index in range(8):
        C=vector(L,[L(int(index%2==j)) for j in range(2)])
        original=C*basis[index//2]/X
        restored=sum((vector(L,[J[index,2*g],J[index,2*g+1]])*q for g,q in enumerate(basis)),vector(L,2))
        if original!=difference(corrections[index])+restored:
            raise ArithmeticError('inverse-index multiplication rewrite failed')
    report=dict(knot='8_11',scalar_component=0,ambient_remainder_dimension=8,
                retained_formal_parameters=['v','N','X3'],exact_zero_pole_flux_identities=2,
                exact_basis_correction_replays=8,third_axis_connection_built=True,
                actual_rank_established=False,third_axis_reduction_complete=False,
                target_remainder_zero_proved=False,boundaries_certified=False,ann_all_proved=False,
                seconds=time.perf_counter()-start)
    save(dict(field=K,second_axis_connection=M,chart_basis=basis,
              inverse_index_multiplication=J,third_axis_connection=third,
              second_axis_flux_corrections=corrections,zero_flux_records=records,report=report),
         str(OUT/'axis3_connection_formal.sobj'))
    (OUT/'axis3_connection_formal.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
