"""Certify the 5_2 C candidate directly in the U-only Newton system.

The candidate is an input, not a proof. Exact intertwining, zero-extension
boundaries, and independent ambient initial data supply the all-index proof.
No scalar Jones recurrence, V, or oriented longitude is used.
"""
import hashlib
import time
from pathlib import Path
from sage.all import QQ,PolynomialRing,matrix,vector,lcm,identity_matrix
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB,polynomial
from figure_eight_pipeline import immutable_export
from twist52_pipeline import RUN
from quantum_longitude import K as TX,SlideReducer


def load_trace(store):
    dependencies={}
    def read(name,j):
        ref=store.get(RUN,'reconstruction',f'{name}:{j}')
        if ref is None:raise ValueError('generate 5_2 diagram inputs first')
        raw=store.get(ref['task'],'result',0)
        dependencies[f'{name}:{j}']={'task':ref['task'],'sha256':digest(raw)}
        return polynomial(raw)
    rows={4+j:read('right',j)-read('left',j) for j in range(6)}
    U=SlideReducer(4,rows).columns([read('U',j) for j in range(4)])
    from le_geometry import peripheral
    from k811_longitude_first_jet import product_jet
    from quantum_longitude import t as tx
    first=product_jet(peripheral(7,5,0)[0],0)[1]
    framing=first(x=-2,y=-2)/6
    assert framing.denominator()==1
    U*=(-TX(tx)**3)**(-int(framing))
    return [[str(c) for c in row] for row in U.rows()],dependencies


def solve(max_degree=8):
    started=time.time();store=Store(DEFAULT_DB)
    T=PolynomialRing(QQ,'t').fraction_field();t=T.gen();q=t**-4;v=t**-2
    PS=PolynomialRing(T,'s');s=PS.gen();K=PS.fraction_field()
    PZ=PolynomialRing(T,'z');z=PZ.gen()
    raw,dependencies=load_trace(store)
    def transport(c):
        c=TX(c)
        def sub(p):
            assert all(j%2==0 for i,j in p.dict())
            # Mirror of the b(7,5) diagram, fixed by ordinary Jones.
            return sum(T(a)*t**(-i)*(z+2)**(j//2) for (i,j),a in p.dict().items())
        return sub(c.numerator())/sub(c.denominator())
    U=matrix(PZ,[[transport(c) for c in row] for row in raw])
    degree_U=max(c.degree() for c in U.list())
    Uj=[matrix(K,4,4,lambda i,j:U[j,i][h]) for h in range(degree_U+1)]
    lam=K(-(v*s+1/(v*s)))
    beta=K(-(q*s-1/(q*s))*(v*q*s-1/(v*q*s)))
    a=K(q*s+1/(q*s))
    H=[K(q**6*s**2*(1-q*s)),K(q**3*s*(1+q-q**2*s+q**4*s**2)),K(1)]
    companion=matrix(K,[[0,1],[-H[0],-H[1]]])
    def shift(F,j):return F.apply_map(lambda c:c(s=q**j*s))
    def back(F):return shift(F,-1)*shift(companion,-1).inverse()
    def Z(F):return a*F+back(F)
    def equation(F):
        out=lam*F+beta*shift(F,1)*companion
        power=F
        for j in range(degree_U+1):
            out-=Uj[j]*power
            power=Z(power)
        return out
    e0=matrix(K,4,2,[1,0,0,0,0,0,0,0]);target=-equation(e0)
    print('U degree',degree_U,'prepared',round(time.time()-started,2),flush=True)
    for degree in range(max_degree+1):
        specs=[(i,j,h) for i in range(1,4) for j in range(2) for h in range(-degree,degree+1)]
        columns=[]
        for i,j,h in specs:
            F=matrix(K,4,2);F[i,j]=s**h;columns.append(equation(F).list())
        den=lcm([c.denominator() for col in columns+[target.list()] for c in col])
        polys=[[PS(c*den) for c in col] for col in columns+[target.list()]]
        height=1+max(p.degree() for col in polys for p in col)
        A=matrix(T,[[col[i][h] for col in polys[:-1]] for i in range(8) for h in range(height)])
        b=vector(T,[polys[-1][i][h] for i in range(8) for h in range(height)])
        print('embedding degree',degree,A.dimensions(),'seconds',round(time.time()-started,2),flush=True)
        try:coefficients=A.solve_right(b)
        except ValueError:continue
        F=e0
        for c,(i,j,h) in zip(coefficients,specs):F[i,j]+=c*s**h
        assert equation(F)==0
        print('FOUND',F,flush=True)
        # The scalar recurrence is monic, so these initial data define a
        # unique sequence c on N. We prove this sequence is the actual C
        # by satisfying the independently derived vector skein system.
        delta=-t**2-t**-2
        from graph_bracket import bracket
        from k811_longitude_first_jet import basis
        from k811_quantum_slide import ambient
        initial=vector(T,[sum(T(c)*t**e for e,c in ambient(bracket(basis(j))).items()) for j in range(4)])
        assert initial==vector(T,[delta**j for j in range(4)])
        c0=T(1)
        c1=T((initial[1]-F[1,0](s=1)*c0)/F[1,1](s=1))
        assert c1==-q**2-q**4
        cvalues=[c0,c1]
        for k in range(degree_U):
            cvalues.append(-H[0](s=q**k)*cvalues[k]-H[1](s=q**k)*cvalues[k+1])
        zero=vector(T,[0]*4)
        def at(k):
            return matrix(T,F(s=q**k))*vector(T,cvalues[k:k+2]) if k>=0 else zero
        assert at(0)==initial
        # Z is multiplication in Newton coordinates, with zero extension
        # at negative indices. Apply it recursively for each low-index check.
        def zpower(j,k):
            if k<0:return zero
            if j==0:return at(k)
            return a(s=q**k)*zpower(j-1,k)+zpower(j-1,k-1)
        boundary=[]
        for k in range(degree_U):
            lhs=lam(s=q**k)*at(k)+beta(s=q**k)*at(k+1)
            rhs=sum((matrix(T,V)*zpower(j,k) for j,V in enumerate(Uj)),zero)
            assert lhs==rhs
            boundary.append({'k':k,'residual':list(map(str,lhs-rhs))})
            print('boundary',k,'PASS',flush=True)
        # Corruption must fail the exact identity, not just a color prefix.
        bad_companion=matrix(K,companion);bad_companion[1,1]-=1
        def badback(G):return shift(G,-1)*shift(bad_companion,-1).inverse()
        bad=lam*F+beta*shift(F,1)*bad_companion
        power=F
        for j,V in enumerate(Uj):
            bad-=V*power;power=a*power+badback(power)
        assert bad!=0
        assert matrix(T,F(s=1))*vector(T,[c0,c1+1])!=initial
        record={'schema':'twist52-C-trace-Newton-intertwiner-v1',
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'dependencies':dependencies,'input_geometric_U':raw,
            'mirror_transport':'t -> t^-1; x unchanged; handedness independently fixed in twist52_pipeline',
            'U_polynomial_in_z':[[str(c) for c in row] for row in U.rows()],
            'degree_U':int(degree_U),'q':'t^-4','v':'t^-2','s':'q^k',
            'z':'M^2+M^-2=x_skein^2-2',
            'candidate_origin':'stored rec_C(5_2) revision 339, proposed before this calculation; its prior finite-window flag is not used as proof',
            'operator':'E^2 + q^3 Q (1+q-q^2 Q+q^4 Q^2) E + q^6 Q^2 (1-q Q)',
            'operator_coefficients':list(map(str,H)),'operator_order':2,
            'state':'w(k)=(c(k),c(k+1)); w(k+1)=T(s)w(k)',
            'companion':[[str(c) for c in row] for row in companion.rows()],
            'embedding_A':[[str(c) for c in row] for row in F.rows()],
            'lambda':str(lam),'beta_next':str(beta),'a':str(a),
            'transformed_system':'(lambda+beta_next E) Cvec = sum_j U_j^T Z^j Cvec; Z=a+E^-1; negative-index Cvec=0',
            'generic_identity':'lambda A(s)+beta_next A(qs)T(s) = sum_j U_j^T Z^j[A(s)w(k)] / w(k)',
            'initial_scalar':list(map(str,[c0,c1])),
            'checks':{'exact_generic_identity':True,'zero_extension_boundaries':boundary,
                'ambient_basis_brackets':list(map(str,initial)),
                'initial_embedding_matches':True,'corrupt_operator_rejected':True,
                'corrupt_initial_data_rejected':True},
            'uniform_Newton_identity_proof':'For B_j=prod_(l=1)^j(z-q^l-q^-l), the normalized trace action L B_j has degree at most j and roots z_1,...,z_(j-1). Its leading coefficient is lambda_j=-(v q^j+v^-1 q^-j); evaluation at z_j gives beta_j=-(q^j-q^-j)(v q^j-v^-1 q^-j). For j=0 the identity is direct. Hence L B_j=lambda_j B_j+beta_j B_(j-1). Newton coefficient comparison gives the displayed matrix system.',
            'global_proof':'Define c by the displayed monic recurrence and the two initial values. Put Cvec_candidate(k)=A(q^k)(c(k),c(k+1)), with zero extension for k<0. The exact generic identity proves the trace system at k>=5: A has only monomial s denominators; backward state propagation through at most five steps divides by H0(q^(k-r)), whose factors 1-q^(k-r+1) have positive exponents for 1<=r<=5 and k>=5. The five explicitly checked boundary equations cover k=0,...,4. Ambient brackets prove Cvec_candidate(0) is the actual initial vector. Since beta_(k+1) is nonzero for every k>=0 over Q(t), induction in the trace system identifies the candidate with the actual inverse-Habiro coefficient vector. The first row of A is (1,0), so the first coordinate is c and the displayed operator annihilates the actual C_5_2 at every k>=0.',
            'Jones_scalar_recurrence_used':False,'stored_C_operator_used_as_candidate':True,
            'stored_C_valid_flag_used_as_proof':False,'V_used':False,
            'oriented_longitude_used':False,'matrix_bindings_read':False,
            'all_k_identity_over_Q_t':True,'minimality_claimed':False,'lean_certified':False}
        task=digest({'schema':record['schema'],'source_sha256':record['source_sha256'],'dependencies':dependencies})
        store.put(task,'result',0,record)
        target_file=immutable_export('twist52_C_trace_solution',record)
        print('PASS all-k P_C C_5_2=0 from U-only Newton system; saved',target_file,
              'seconds',round(time.time()-started,2),flush=True)
        return record
    raise RuntimeError('bounded Laurent embedding not found')

if __name__=='__main__':solve()
