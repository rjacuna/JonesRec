"""Construct an inverse-Habiro certificate from the figure-eight trace U."""
import time
import hashlib
from pathlib import Path
from sage.all import QQ,GF,PolynomialRing,matrix,vector,lcm,prod,gcd
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB
from figure_eight_pipeline import RUN,immutable_export


def search(probe=False,start_order=7,start_degree=7):
    ts=PolynomialRing(QQ,names=('t','s'));t,s=ts.gens();K=ts.fraction_field()
    if probe:K=GF(1000003);t=K(2);s=K(3)
    PM=PolynomialRing(K,'M');M=PM.gen();F=PM.fraction_field();q=K(t**-4);v=K(t**-2)
    from quantum_longitude import K as TX
    raw=Store(DEFAULT_DB).get(RUN,'matrix',0)['U']
    def transport(c):
        c=TX(c)
        def sub(p):return sum(F(a)*t**i*(-(M+1/M))**j for (i,j),a in p.dict().items())
        return sub(c.numerator())/sub(c.denominator())
    U=matrix(F,[[transport(c) for c in row] for row in raw])
    def shift(f,j):
        f=F(f);return f.numerator()(v**j*M)/f.denominator()(v**j*M)
    z=M**2+M**-2
    qint2=(M**2-M**-2)/(v-1/v)
    start=time.time()
    for d in range(start_order,9):
        a=q**(d+1)*s
        Z=z-a-1/a
        kp=v*(M**2-q**(d+1)*s)/(1-q**(d+2)*s*M**2)
        km=v*(1-q**(d+1)*s*M**2)/(M**2-q**(d+2)*s)
        targets=[]
        for r in range(d+1):
            relative=prod(z-q**(h+1)*s-1/(q**(h+1)*s) for h in range(r+1,d+1))
            targets.append(vector(F,[qint2*relative,0,0]))
        for degree in range(start_degree,11):
            columns=list(targets)
            specs=[]
            for j in range(3):
                for h in range(1,degree+1):
                    R=M**(2*h)-M**(-2*h)
                    diag=km*shift(Z*R,-1)+kp*shift(Z*R,1)
                    column=Z*R*U.column(j)
                    column[j]-=diag
                    columns.append(column);specs.append((j,h))
            common=lcm([c.denominator() for col in columns for c in col])
            polys=[[PM(c*common) for c in col] for col in columns]
            height=max(p.degree() for col in polys for p in col)+1
            A=matrix(K,[[col[j][h] for col in polys] for j in range(3) for h in range(height)])
            print('search',d,degree,A.dimensions(),'seconds',round(time.time()-start,2),flush=True)
            if probe:rows=A.right_kernel().basis()
            else:
                import sys
                sys.path.insert(0,'aj')
                from multitelescoping import fraction_free_kernel
                rows=fraction_free_kernel(A)
            for row in rows:
                if not any(row[:d+1]):continue
                if probe:
                    scale=row[d] if row[d] else next(c for c in row[:d+1] if c)
                    row=row/scale
                else:
                    # Clear every coefficient of the whole certificate, not
                    # just the telescoper: no exceptional k is introduced.
                    denominator=lcm([c.denominator() for c in row])
                    numerators=[ts(c*denominator) for c in row]
                    content=gcd(numerators)
                    row=vector(K,[c//content for c in numerators])
                coefficients=list(row[:d+1]);R=[F(0)]*3
                for c,(j,h) in zip(row[d+1:],specs):R[j]+=c*(M**(2*h)-M**(-2*h))
                S=vector(F,[Z*r for r in R])
                target=sum((coefficients[r]*targets[r] for r in range(d+1)),vector(F,[0,0,0]))
                rhs=km*S.apply_map(lambda c:shift(c,-1))+kp*S.apply_map(lambda c:shift(c,1))-U*S
                assert target==rhs
                assert coefficients[-1]
                bad=list(coefficients);bad[0]+=1
                assert sum((bad[r]*targets[r] for r in range(d+1)),vector(F,[0,0,0])) != rhs
                if probe:
                    print('PROBE ONLY candidate order',d,'degree',degree,flush=True)
                    return coefficients,S
                # Only M^2 occurs. Both edge values vanish, so G=g_(k+d) S
                # has support in |N| <= k+d; all outside support strips vanish.
                def at_u(f,u):
                    f=F(f)
                    def ev(p):
                        assert all(j%2==0 for j in p.exponents())
                        return sum(c*u**(j//2) for j,c in p.dict().items())
                    return ev(f.numerator())/ev(f.denominator())
                for c in S:
                    assert at_u(c,q**(d+1)*s)==0
                    assert at_u(c,1/(q**(d+1)*s))==0
                    assert shift(c,0)(M=1/M)==-c
                    assert len(c.denominator().dict())==1
                assert all(c.denominator()==1 for c in row)
                def encode(c):return [[int(i),int(j),int(a)] for (i,j),a in sorted(ts(c).dict().items())]
                record={'schema':'figure-eight-U-only-inverse-habiro-certificate-v1',
                        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                        'q':'t^-4','Q':'s=q^k','operator_order':d,
                        'operator_coefficients':[encode(c) for c in coefficients],
                        'coefficient_encoding':'coefficient[i]=sum c*t^a*s^b for [a,b,c] in table; operator=sum coefficient[i] E_k^i',
                        'certificate_R_coefficients':[{'coordinate':j,'power':h,'coefficient':encode(c)} for c,(j,h) in zip(row[d+1:],specs) if c],
                        'certificate_S':'S=(M^2+M^-2-q^(d+1)s-q^(-d-1)/s)*R; R_j=sum c_jh*(M^(2h)-M^(-2h))',
                        'certificate_G':'G(k,N)=g(k+d,N) S(k,N)',
                        'identity':'[2N] sum_r a_r g(k+r,N)e0 = G(k,N-1)+G(k,N+1)-U_N G(k,N)',
                        'input_U':raw,'input_U_sha256':digest(raw),
                        'oriented_longitude_used':False,'V_used':False,
                        'Jones_scalar_recurrence_used':False,'stored_C_operator_used':False,
                        'exact_interior_identity':True,'edge_S_values_zero':True,
                        'all_coefficients_polynomial_t_s':True,
                        'certificate_M_denominators_monomial':True,
                        'boundary_argument':'for |N|<=k+d+1 use the exact rational identity, whose kernel ratios have no poles there; S vanishes at N=+/- (k+d+1); outside this interval both sides of the undivided identity vanish',
                        'global_annihilation_argument':'odd extension of unreduced evaluations satisfies f(N+1)+f(N-1)=U_N^T f(N); sum the finite-support adjoint identity over Z and divide by 2',
                        'negative_constant_coefficient_rejected':True,
                        'right_divisible_by_E_minus_one':sum(coefficients)==0,
                        'minimality_claimed':False,'lean_certified':False}
                # Right division by E-1 involves no coefficient shifts.
                quotient=[-sum(coefficients[:j+1]) for j in range(d)]
                remainder=sum(coefficients)
                assert coefficients==[-quotient[0]]+[quotient[j-1]-quotient[j] for j in range(1,d)]+[quotient[-1]+remainder]
                record['right_quotient_E_minus_one']=[encode(c) for c in quotient]
                record['right_remainder_E_minus_one']=encode(remainder)
                task=digest({'schema':record['schema'],'source_sha256':record['source_sha256'],'input_U_sha256':record['input_U_sha256'],'order':d,'degree':degree})
                Store(DEFAULT_DB).put(task,'result',0,record)
                target_file=immutable_export('figure_eight_C_peripheral_certificate',record)
                print('PASS exact order',d,'certificate; all integer support boundaries; changed coefficient rejected; right remainder',remainder,flush=True)
                print('Saved',target_file,'seconds',round(time.time()-start,2),flush=True)
                return record
    raise RuntimeError('bounded ansatz exhausted')


if __name__=='__main__':
    import sys
    search('--probe' in sys.argv)
