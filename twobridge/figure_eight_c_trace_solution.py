"""Prove C_4_1(k)=1 from U alone, by an exact Newton-system solution.

sage -python twobridge/figure_eight_c_trace_solution.py
No Jones scalar recurrence, stored C operator, V or oriented matrix is read.
"""
import hashlib
import time
from pathlib import Path
from sage.all import QQ,PolynomialRing,matrix,vector,lcm
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB,polynomial
from figure_eight_pipeline import RUN,immutable_export
from quantum_longitude import K as TX,SlideReducer


def load_trace(store):
    """Rebuild only U from existing independent diagram reconstructions."""
    dependencies={}
    def read(name,j):
        ref=store.get(RUN,'reconstruction',f'{name}:{j}')
        if ref is None:raise ValueError('generate figure-eight diagram inputs first')
        raw=store.get(ref['task'],'result',0)
        dependencies[f'{name}:{j}']={'task':ref['task'],'sha256':digest(raw)}
        return polynomial(raw)
    rows={3+j:read('right',j)-read('left',j) for j in range(4)}
    U=SlideReducer(3,rows).columns([read('U',j) for j in range(3)])
    from le_geometry import peripheral
    from k811_longitude_first_jet import product_jet
    from quantum_longitude import t as tx
    first=product_jet(peripheral(5,3,0)[0],0)[1]
    framing=first(x=-2,y=-2)/6
    assert framing.denominator()==1
    U*=(-TX(tx)**3)**(-int(framing))
    return [[str(c) for c in row] for row in U.rows()],dependencies


def solve():
    started=time.time();store=Store(DEFAULT_DB)
    T=PolynomialRing(QQ,'t').fraction_field();t=T.gen();q=t**-4;v=t**-2
    PS=PolynomialRing(T,'s');s=PS.gen();K=PS.fraction_field()
    PZ=PolynomialRing(T,'z');z=PZ.gen()
    raw,dependencies=load_trace(store)
    def transport(c):
        c=TX(c)
        def sub(p):
            assert all(j%2==0 for i,j in p.dict())
            return sum(T(a)*t**i*(z+2)**(j//2) for (i,j),a in p.dict().items())
        return sub(c.numerator())/sub(c.denominator())
    U=matrix(PZ,[[transport(c) for c in row] for row in raw])
    Uj=[matrix(K,3,3,lambda i,j:U[j,i][h]) for h in range(3)]
    a=q*s+1/(q*s);am=s+1/s
    lam=-(v*s+1/(v*s))
    beta=-(q*s-1/(q*s))*(v*q*s-1/(v*q*s))
    # Check instances of the universal Newton intertwining identity.
    # Its all-j proof uses degree, the zeros z_1,...,z_(j-1), and evaluation
    # at z_j; the resulting beta_j is - (v-v^-1)^2 [2j][2j+1].
    PM=PolynomialRing(T,'M');MM=PM.gen();MF=PM.fraction_field()
    zz=MM**2+MM**-2
    rp=-(v*MM-1/(v*MM))/(MM-1/MM)
    rm=-(MM/v-v/MM)/(MM-1/MM)
    B=MF(1);previous=MF(0)
    for j in range(7):
        def mshift(f,factor):return f.numerator()(factor*MM)/f.denominator()(factor*MM)
        lhs=rp*mshift(B,v)+rm*mshift(B,1/v)
        eigen=-(v*q**j+1/(v*q**j))
        lower=-(q**j-q**(-j))*(v*q**j-1/(v*q**j))
        assert lhs==eigen*B+lower*previous
        previous=B;B*=zz-q**(j+1)-q**(-j-1)
    def shift(F,j):return F.apply_map(lambda c:c(s=q**j*s))
    def equation(F):
        return (lam*F+beta*shift(F,1)-Uj[0]*F-
                Uj[1]*(a*F+shift(F,-1))-
                Uj[2]*(a*a*F+(a+am)*shift(F,-1)+shift(F,-2)))
    e0=vector(K,[1,0,0]);target=-equation(e0)
    for degree in range(0,9):
        specs=[(i,h) for i in (1,2) for h in range(-degree,degree+1)]
        columns=[]
        for i,h in specs:
            F=vector(K,[0,0,0]);F[i]=s**h;columns.append(equation(F))
        den=lcm([c.denominator() for col in columns+[target] for c in col])
        polys=[[PS(c*den) for c in col] for col in columns+[target]]
        height=1+max(p.degree() for col in polys for p in col)
        A=matrix(T,[[col[i][h] for col in polys[:-1]] for i in range(3) for h in range(height)])
        b=vector(T,[polys[-1][i][h] for i in range(3) for h in range(height)])
        print('vector solution degree',degree,A.dimensions(),flush=True)
        try:coefficients=A.solve_right(b)
        except ValueError:continue
        F=e0
        for c,(i,h) in zip(coefficients,specs):F[i]+=c*s**h
        assert equation(F)==0
        assert F==vector(K,[1,-v-1/(v*s),1+(1+q)/s+1/(q*s*s)])
        bad=F+s**3*e0
        assert equation(bad)!=0
        print('FOUND vector',list(map(str,F)),flush=True)
        # Check the two places where the backward Newton coefficients vanish.
        zero=vector(T,[0,0,0])
        def at(k):return vector(T,[c(s=q**k) for c in F]) if k>=0 else zero
        for k in (0,1):
            lhs=lam(s=q**k)*at(k)+beta(s=q**k)*at(k+1)
            rhs=(Uj[0]*at(k)+Uj[1]*(a(s=q**k)*at(k)+at(k-1))+
                 Uj[2]*(a(s=q**k)**2*at(k)+(a(s=q**k)+am(s=q**k))*at(k-1)+at(k-2)))
            assert lhs==rhs
            print('boundary',k,list(map(str,lhs-rhs)),flush=True)
        delta=-t**2-t**-2
        from graph_bracket import bracket
        from k811_longitude_first_jet import basis
        from k811_quantum_slide import ambient
        initial=vector(T,[sum(T(c)*t**e for e,c in ambient(bracket(basis(j))).items()) for j in range(3)])
        assert initial==vector(T,[1,delta,delta**2])
        assert at(0)==initial
        # Compare the stored candidate only after the complete proof calculation.
        # Keeping this out entirely avoids turning a stored guess into an input.
        record={'schema':'figure-eight-C-trace-Newton-solution-v1',
                'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                'dependencies':dependencies,'input_U':raw,
                'U_polynomial_in_z':[[str(c) for c in row] for row in U.rows()],
                'q':'t^-4','v':'t^-2','s':'q^k','z':'M^2+M^-2=x_skein^2-2',
                'vector_Newton_coefficients':list(map(str,F)),
                'operator':'E_k - 1','operator_coefficients':[-1,1],
                'operator_order':1,'first_coordinate_identically_one':True,
                'multiplication_by_z':'Z=a_k+E_k^-1; a_k=q^(k+1)+q^(-k-1); negative-index coefficients are zero',
                'trace_intertwiner':'L_Newton=lambda_k+beta_(k+1) E_k',
                'lambda':str(lam),'beta_next':str(beta),
                'transformed_system':'(lambda+beta_next E) Cvec = (U0^T+U1^T Z+U2^T Z^2) Cvec',
                'checks':{'generic_vector_identity':True,'k_0_boundary':True,'k_1_boundary':True,
                          'initial_from_independent_ambient_basis_brackets':list(map(str,initial)),
                          'changed_first_coordinate_by_s_cubed_rejected':True,'Newton_identity_symbolic_instances':7},
                'uniform_Newton_identity_proof':'L B_j has degree <=j and vanishes at z_1,...,z_(j-1); its leading coefficient is lambda_j; evaluation at z_j gives beta_j=-delta^2[2j][2j+1]. At j=0, L1=lambda_0. Newton uniqueness then gives the all-k intertwiner.',
                'global_uniqueness_proof':'beta_(k+1) is nonzero for every k>=0 over Q(t), since its factors are nonzero quantum integers of positive indices. The transformed system determines Cvec(k+1) from Cvec(k),Cvec(k-1),Cvec(k-2). The displayed solution satisfies the generic identity, the k=0,1 boundary equations, and the initial ambient bracket vector. Induction identifies it with the inverse Habiro transform of the actual skein evaluations.',
                'Jones_scalar_recurrence_used':False,'stored_C_operator_used':False,
                'oriented_longitude_used':False,'V_used':False,'matrix_bindings_read':False,
                'all_k_identity_over_Q_t':True,'lean_certified':False}
        task=digest({'schema':record['schema'],'source_sha256':record['source_sha256'],'dependencies':dependencies})
        store.put(task,'result',0,record)
        target_file=immutable_export('figure_eight_C_trace_solution',record)
        print('PASS all-k C(k)=1 from U-only Newton system; P_C=E_k-1; saved',target_file,
              'seconds',round(time.time()-started,2),flush=True)
        return record
    raise RuntimeError('bounded Laurent solution not found')


if __name__=='__main__':solve()
