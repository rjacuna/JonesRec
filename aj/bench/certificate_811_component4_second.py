"""Actual0/4 coupled second-axis pole reduction, with both indices formal.

A specialized search stage keeps X2,X3 symbolic and all original Ahat
coefficients. Exact rational replay validates each source-column rewrite;
it is not a characteristic-zero or all-index annihilation certificate.
"""
import json,sys,time,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT

def reduce_matrix(source,M,v,N,highest_pole):
    L=M.base_ring();R=L.ring();Y=R.gen();K=R.base_ring();dim=M.ncols();x0=v**2*N**2;p=1/(v**4*N**2);s=1/v**2
    def shift(f):return L(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    def delta(b):return b.apply_map(shift)*M-b
    def at(f,a):return f.numerator()(a)/f.denominator()(a)
    def residue(f,a):
        if f.denominator()(a):return K(0)
        q,r=f.denominator().quo_rem(Y-a)
        if r or not q(a):raise ArithmeticError('moving source pole not simple')
        return f.numerator()(a)/q(a)
    t=vector(L,source);b=vector(L,dim);pieces=[]
    for kind in ['negative','positive']:
        for j in range(highest_pole,2 if kind=='negative' else 1,-1):
            a=1/(v**(2*j)*N**2) if kind=='negative' else v**(2*j)*N**2
            res=vector(K,[residue(f,a) for f in t])
            if not any(res):continue
            if kind=='negative':
                C=v**2*res*M.apply_map(lambda f:at(f,a)).change_ring(K).inverse();alpha=v**2*a
            else:C=-res;alpha=a
            piece=C.change_ring(L)*(L(1)/(Y-alpha)-1/(x0-alpha));t-=delta(piece);b+=piece
            if any(not f.denominator()(a) for f in t):raise ArithmeticError('coupled source pole not removed')
            pieces.append(dict(kind=kind,pole_orbit_index=j,coefficient=C,flux_pole=alpha))
    zero_res=vector(K,[residue(f,K(0)) for f in t])
    if any(zero_res):
        zero_constraint=M.apply_map(lambda f:at(f,K(0))).change_ring(K)/v**2-matrix.identity(K,dim)
        try:C=zero_constraint.transpose().solve_right(zero_res)
        except ValueError:raise ArithmeticError('zero-orbit source outside exact row image')
        if C*zero_constraint!=zero_res:raise ArithmeticError('zero-orbit image replay failed')
        piece=C.change_ring(L)*(L(1)/Y-1/x0);t-=delta(piece);b+=piece
        pieces.append(dict(kind='zero',coefficient=C,flux_pole=K(0)))
    allowed=(Y-p)*(Y-s)**2
    for f in t:
        if allowed.quo_rem(f.denominator())[1]:raise ArithmeticError('remaining source pole outside20-chart: '+str(f.denominator().factor()))
        if f and f.numerator().degree()>f.denominator().degree():raise ArithmeticError('remaining source unbounded at infinity')
    const=vector(K,[at(f,Y) if not f.denominator().degree() else (f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if f.numerator().degree()==f.denominator().degree() else K(0)) for f in t])
    # Extract all declared chart coefficients independently.
    base=vector(K,[residue(f,p) for f in t]);self2=vector(K,[at(f*(Y-s)**2,s) for f in t]);self1=vector(K,[at((f*(Y-s)**2).derivative(),s) for f in t])
    rem=const.change_ring(L)+base.change_ring(L)/(Y-p)+self1.change_ring(L)/(Y-s)+self2.change_ring(L)/(Y-s)**2
    if t!=rem or source!=delta(b)+rem:raise ArithmeticError('independent original coupled second-source replay failed')
    if any(f.numerator()(x0) for f in b):raise ArithmeticError('coupled second normalization lost')
    return dict(source=source,flux=b,remainder=rem,coefficients=[const,base,self1,self2],pieces=pieces,exact_original_coupled_replay=True)

def main():
    start=time.perf_counter();source=load(str(OUT/'component4_firstaxis_fiber_colors14.sobj'));chart=load(str(OUT/'component4_quotient_formal.sobj'))
    if not source['report'].get('actual_ordered_color_readout_independently_checked') or not source['report'].get('reversed_color_readout_rejected_at_2_3'):raise ArithmeticError('second-source input lacks independent ordered color regression')
    F=GF(1000003);v=F(2);N=F(3);B=PolynomialRing(F,'X3');K=B.fraction_field();Z=K(B.gen());R=PolynomialRing(K,'X2');Y=R.gen();L=R.fraction_field()
    def from_formal(f):
        def pol(p):
            out=R(0)
            for (a,b,c,d),z in p.dict().items():out+=F(z)*v**a*N**b*Y**c*Z**d
            return out
        return L(pol(f.numerator()))/pol(f.denominator())
    def from_source(f):
        def pol(p):return sum((F(z)*Y**c*Z**d for (c,d),z in p.dict().items()),R(0))
        return L(pol(f.numerator()))/pol(f.denominator())
    M=chart['connections'][0].apply_map(from_formal).change_ring(L)
    raw=json.loads((ROOT/'out/qholo/8_11_ahat.json').read_text());operator=[F(0)]*14
    powers_v={e:v**(-2*e) for e in {row[2] for row in raw['coefficients']}};powers_N={j:N**(-2*j) for j in {row[1] for row in raw['coefficients']}}
    for b,j,e,c in raw['coefficients']:operator[b]+=F(c)*powers_v[e]*powers_N[j]
    records=[];fr2=L(1);fr3=K(1);target=vector(L,5);totalflux=vector(L,5);remainder=vector(L,5)
    for rec in source['records']:
        r=rec['color']
        if r:
            fr2*=L(v**(2*r)*N**2-Y)/(v**(2*r+2)*N**2*Y-1);fr3*=K(v**(2*r)*N**2-Z)/(v**(2*r+2)*N**2*Z-1)
        src=vector(L,[from_source(f) for f in rec['lower']['remainder']+rec['upper']['remainder']])*fr2*fr3
        reduced=reduce_matrix(src,M,v,N,r+1);reduced['color']=r;records.append(reduced)
        gamma=N**(-4*r)*v**(-2*r*r)*(v**2*N**2-1)/(v**(2*r+2)*N**2-1);weight=operator[r]*gamma
        target+=weight*src;totalflux+=weight*reduced['flux'];remainder+=weight*reduced['remainder']
        print(json.dumps(dict(phase='actual0_4_second_axis_color',color=r,pieces=len(reduced['pieces']),seconds=time.perf_counter()-start)),flush=True)
    def shift(f):return L(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    if target!=totalflux.apply_map(shift)*M-totalflux+remainder:raise ArithmeticError('fixed-Ahat coupled second replay differs')
    report=dict(knot='8_11',original_tensor_coordinates=[0,4],prime=1000003,v=2,N=3,formal_indices=['X2','X3'],first_axis_quotient_dimension=5,second_axis_ambient_dimension=20,exact_original_coupled_source_column_replays=len(records),exact_fixed_Ahat_reduction_replay=True,target_sha256=hashlib.sha256((ROOT/'out/qholo/8_11_ahat.json').read_bytes()).hexdigest(),third_axis_residual_nonzero_coordinates=[i for i,f in enumerate(remainder) if f],characteristic_zero_proved=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,connection=M,records=records,operator_coefficients=operator,target=target,totalflux=totalflux,remainder=remainder,report=report),str(OUT/'component4_second_coupled_fiber.sobj'))
    (OUT/'component4_second_coupled_fiber.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
