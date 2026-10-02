"""Actual original0/4 coupled first-axis source quotient.

The negative two-index vertex changes the diagonal source law. Derive it
from the stored actual network, retain the0->4 forcing, and reduce its
rational top channel to [1,X1,1/(X1-beta2)]. This is an exact generic
quotient operation; finite-sum faces and fixed Ahat closure stay open.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,load,save,matrix
from certificate_811_axis_reduction import reduce_first_axis
from certificate_811_local import OUT

def reduce_top_axis(f,rho,v,N,highest_pole):
    L=f.parent();R=L.ring();X=R.gen();K=R.base_ring();x0=v**2*N**2;s=1/v**2;p=1/(v**4*N**2)
    def shift(b):return L(b.numerator()(v**2*X))/b.denominator()(v**2*X)
    def delta(b):return rho*shift(b)-b
    t=f;b=L(0);steps=[]
    for j in range(highest_pole,2,-1):
        beta=1/(v**(2*j)*N**2)
        if t.denominator()(beta):continue
        q,r=t.denominator().quo_rem(X-beta)
        if r or not q(beta):raise ArithmeticError('top source moving pole is not simple')
        residue=t.numerator()(beta)/q(beta)
        C=v**2*residue/(rho.numerator()(beta)/rho.denominator()(beta))
        piece=L(C)/(X-v**2*beta)-C/(x0-v**2*beta)
        t-=delta(piece);b+=piece
        if not t.denominator()(beta):raise ArithmeticError('top source pole not eliminated')
        steps.append(dict(kind='moving',index=j,coefficient=C))
    for j in range(highest_pole,1,-1):
        alpha=v**(2*j)*N**2
        if t.denominator()(alpha):continue
        q,r=t.denominator().quo_rem(X-alpha)
        if r or not q(alpha):raise ArithmeticError('top positive pole is not simple')
        C=-t.numerator()(alpha)/q(alpha)
        piece=L(C)/(X-alpha)-C/(x0-alpha)
        t-=delta(piece);b+=piece
        if not t.denominator()(alpha):raise ArithmeticError('top positive pole not eliminated')
        steps.append(dict(kind='positive_moving',index=j,coefficient=C))
    while t and t.numerator().degree()-t.denominator().degree()>1:
        d=t.numerator().degree()-t.denominator().degree();a=t.numerator().leading_coefficient()/t.denominator().leading_coefficient()
        C=a/(v**(2*d-2)-1);piece=L(C*(X-x0)*X**(d-1));t-=delta(piece);b+=piece
        steps.append(dict(kind='infinity',degree=d,coefficient=C))
    if not t.denominator()(s):
        q,r=t.denominator().quo_rem(X-s)
        if r or not q(s):raise ArithmeticError('top self pole is not simple')
        C=t.numerator()(s)/q(s)/(s*(s-x0));piece=L(C*(X-x0));t-=delta(piece);b+=piece
        steps.append(dict(kind='self',coefficient=C))
    if t.denominator().degree()>1 or (t.denominator().degree()==1 and t.denominator()(p)):
        raise ArithmeticError('top remainder outside declared3-state chart: '+str(t.denominator().factor()))
    polynomial,proper=t.numerator().quo_rem(t.denominator());c=[K(polynomial[i]) for i in range(2)]
    if polynomial.degree()>1:raise ArithmeticError('top infinity resonance degree exceeded')
    c.append(K(proper(p)/t.denominator().quo_rem(X-p)[0](p)) if proper else K(0))
    rest=L(c[0])+c[1]*X+L(c[2])/(X-p)
    if t!=rest or f!=delta(b)+rest:raise ArithmeticError('independent top quotient identity failed')
    if b.numerator()(x0):raise ArithmeticError('top normalization lost')
    return dict(source=f,flux=b,remainder=c,steps=steps,identity_verified=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--formal',action='store_true');ap.add_argument('--colors',type=int,default=4);args=ap.parse_args();start=time.perf_counter()
    if args.formal:
        B=PolynomialRing(QQ,names=('v','N','X2','X3'));K=B.fraction_field();v,N,Y,Z=map(K,B.gens())
    else:
        F=GF(1000003);B=PolynomialRing(F,names=('X2','X3'));K=B.fraction_field();Y,Z=map(K,B.gens());v=K(2);N=K(3)
    R=PolynomialRing(K,'X1');X=R.gen();L=R.fraction_field();network=load(str(OUT/'network_flat_state.sobj'))
    def square(f,nn=N):
        def pol(p):
            out=R(0)
            for (a,b,c,d,e),z in p.dict().items():
                if c%2 or d%2 or e%2:raise ArithmeticError('odd source exponent')
                out+=K(z)*v**a*nn**b*X**(c//2)*Y**(d//2)*Z**(e//2)
            return out
        return L(pol(f.numerator()))/pol(f.denominator())
    M=network['transports'][0];scale=network['scalar_index_ratios'][0]
    rho0=square(scale*M[0,0]);cross=square(scale*M[0,4]);rho4=square(scale*M[4,4])
    expected=L(X*(X-v**2*N**2))/((X-N**2)*(v**2*X-1))
    if rho4!=expected:raise ArithmeticError('actual negative top diagonal differs')
    def shift(b):return L(b.numerator()(v**2*X))/b.denominator()(v**2*X)
    def delta0(b):return rho0*shift(b)-b
    def delta4(b):return rho4*shift(b)-b
    C=network['transports'][3];Crel=matrix(L,2,2,lambda i,j:square(C[[0,4][i],[0,4][j]]/C[0,0]))
    raw=L(1);readout=[L(1),L(0)];diagonal=L(1);records=[]
    for color in range(args.colors):
        if color:
            raw*=L(v**(2*color)*N**2-X)/(v**(2*color+2)*N**2*X-1)
            Cr=matrix(L,2,2,lambda i,j:square(C[[0,4][i],[0,4][j]]/C[0,0],N*v**(color-1)))
            readout=[L(1),readout[1]+diagonal]
            diagonal*=Cr[1,1]
            ordered=matrix.identity(L,2);forward=matrix.identity(L,2)
            for offset in range(color):
                actual=matrix(L,2,2,lambda i,j:square(C[[0,4][i],[0,4][j]]/C[0,0],N*v**offset))
                ordered=actual*ordered;forward=forward*actual
            if readout!=list(ordered.row(0)):raise ArithmeticError('actual ordered source-color readout differs')
            if color in [2,3] and ordered.row(0)==forward.row(0):raise ArithmeticError('color-order regression failed to distinguish reversed source')
        src0=raw*readout[0];src4=raw*readout[1]
        lower=reduce_first_axis(src0,rho0,v,N,Y,color+1)
        forced=src4-cross*shift(lower['flux'])
        upper=reduce_top_axis(forced,rho4,v,N,color+1)
        if src0!=delta0(lower['flux'])+lower['remainder'][0]+lower['remainder'][1]/(X-1/(v**4*N**2)):
            raise ArithmeticError('original lower replay failed')
        if src4!=cross*shift(lower['flux'])+delta4(upper['flux'])+sum((upper['remainder'][i]*[1,X,1/(X-1/(v**4*N**2))][i] for i in range(3)),L(0)):
            raise ArithmeticError('original coupled upper replay failed')
        records.append(dict(color=color,original_source=[src0,src4],lower=lower,upper=upper,all_cross_retained=True))
        print(json.dumps(dict(phase='actual_coupled_first_axis_color',color=color,seconds=time.perf_counter()-start)),flush=True)
    report=dict(knot='8_11',original_tensor_coordinates=[0,4],formal_parameters=['v','N','X1','X2','X3'] if args.formal else ['X1','X2','X3'],characteristic_zero=args.formal,actual_top_diagonal_identity_verified=True,top_diagonal_independent_X2_X3=True,quotient_dimension=5,exact_original_coupled_source_replays=len(records),actual_ordered_color_readout_independently_checked=True,reversed_color_readout_rejected_at_2_3=True,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    stem='component4_firstaxis_'+('formal' if args.formal else 'fiber')+f'_colors{args.colors}'
    save(dict(field=K,source_diagonal=rho0,source_cross=cross,top_diagonal=rho4,top_remainder_basis=[L(1),L(X),L(1)/(X-1/(v**4*N**2))],records=records,report=report),str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
