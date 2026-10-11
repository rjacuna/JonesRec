"""Test the fixed order-six Green target modulo (t+1)^2.

The longitude and slide jets come from the actual diagrams.  The unknown
first derivative of the current is solved over Q(s), without assuming that
the stored H annihilates anything.  This is a necessary deformation test,
not a generic quantum peripheral certificate.
"""
import hashlib
import json
import time
from pathlib import Path

from sage.all import QQ, PolynomialRing, matrix, vector, lcm
from bracket_first_jet import y
from k811_longitude_first_jet import product_jet
from le_geometry import peripheral
from slide_geometry import slide
from six_three_unboil import read_operator
from skein_store import Store, digest
from trefoil_pipeline import ROOT, DEFAULT_DB
from figure_eight_pipeline import immutable_export


def longitude_jet():
    X = PolynomialRing(QQ, 'x'); x = X.gen()
    Y = PolynomialRing(X.fraction_field(), 'y'); yy = Y.gen()
    def poly(p):
        return Y(sum(c*x**a*yy**b for (a,b),c in p.dict().items()))
    left, right = slide(13,5)
    l0,l1 = product_jet(left,0); r0,r1 = product_jet(right,0)
    _,ll1 = product_jet(left,1); _,rr1 = product_jet(right,1)
    g0,g1,hg = map(poly,(r0-l0,r1-l1,rr1-ll1-y*(r1-l1)))
    rows = {}
    for j in range(20):
        a = g0*yy**j
        b = g1*yy**j + (j*yy**(j-1)*hg if j else 0)
        n = a.degree(); c,d = a[n],b[n]
        rows[n] = a/c,b/c-d*a/c**2
    def reduce(a,b):
        a,b = poly(a),poly(b)
        while max(a.degree(),b.degree()) >= 7:
            n = max(a.degree(),b.degree()); r,s = rows[n]; c,d = a[n],b[n]
            a,b = a-c*r,b-d*r-c*s
        return a,b
    curve = peripheral(13,5,0)[0]
    p0,p1 = product_jet(curve,0); _,q1 = product_jet(curve,1)
    correction = q1-y*p1
    framing = p1(x=-2,y=-2)/6
    assert framing.denominator() == 1
    columns = [reduce(p0*y**j,p1*y**j+(j*y**(j-1)*correction if j else 0))
               for j in range(7)]
    U0 = matrix(X.fraction_field(),7,7,lambda i,j:columns[j][0][i])
    U1 = matrix(X.fraction_field(),7,7,lambda i,j:columns[j][1][i])+3*framing*U0
    return U0,U1,int(framing)


def rational_specialization_certificate(operator, rhs, Z):
    """Prove a Laurent obstruction by exact rational solving at s=2.

    Invertibility over Q(u) implies the generic unique solution is regular
    in s at 2 (over Q(u)). If that solution were Laurent in u over Q(s),
    all its finitely many coefficients would consequently be regular at
    s=2, so its specialization would be Laurent as well.
    """
    P=PolynomialRing(QQ,'u'); u=P.gen(); F=P.fraction_field()
    def specialize(c):
        def poly(p):return sum(F(a(s=2))*u**j for j,a in p.dict().items())
        return poly(c.numerator())/poly(c.denominator())
    A=(Z*operator).apply_map(specialize); b=rhs.apply_map(specialize)
    print('solving exact rational first-jet current at s=2',flush=True)
    determinant=A.det()
    assert determinant
    r=A.solve_right(b)
    assert A*r==b
    poles=[{'coordinate':i,'denominator':str(c.denominator())}
           for i,c in enumerate(r) if len(c.denominator().dict())>1]
    print('exact rational diagnosis; non-Laurent coordinates',len(poles),flush=True)
    return {'s':2,'determinant':str(determinant),'R1':list(map(str,r)),
            'specialized_matrix':[[str(c) for c in row] for row in A.rows()],
            'specialized_target':list(map(str,b)),
            'exact_linear_identity':True,'unique_rational_solution':True,
            'nonmonomial_denominators':poles,
            'no_Laurent_current_first_derivative_at_any_support':bool(poles),
            'scope':'currents S=Z_d R with R Laurent in u, regular at t=-1, and the fixed classical current; this is not nonmembership in an unrestricted peripheral ideal'}


def run(max_degree=12, adjust_factor=False, diagnose=False):
    started=time.time(); store=Store(DEFAULT_DB)
    source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    classical_path=ROOT/'aj/data/six_three_classical_green_73c52db962847de5.json'
    classical=json.loads(classical_path.read_text())
    candidate_path=ROOT/'aj/data/six_three_PChat_unboiling_candidate_fcea76fa3538d7ba.json'
    candidate=json.loads(candidate_path.read_text())
    task=digest({'schema':'six-three-fixed-Green-first-jet-v1','source':source,
                 'classical':digest(classical),'candidate':digest(candidate),
                 'max_degree':max_degree, 'adjust_factor':adjust_factor,
                 'rational_diagnosis':diagnose})
    old=store.get(task,'result',0)
    if old is not None:
        print('REUSED',task,flush=True); return old
    S=PolynomialRing(QQ,'s'); K=S.fraction_field(); s=K.gen()
    P=PolynomialRing(K,'u'); u=P.gen(); F=P.fraction_field()
    def transport(c):
        assert all(j%2==0 for j in c.numerator().dict())
        assert all(j%2==0 for j in c.denominator().dict())
        def sub(p):return sum(F(v)*(u+2+1/u)**(j//2) for j,v in p.dict().items())
        return sub(c.numerator())/sub(c.denominator())
    saved=store.get(task,'longitude_jet',0)
    if saved is None:
        previous=ROOT/'aj/data/six_three_Green_first_jet_12648925fc019a03.json'
        if previous.exists():saved=json.loads(previous.read_text())['diagram_jet']
    if saved is None:
        U0,U1,framing=longitude_jet()
        saved={'U0':[[str(c) for c in row] for row in U0.rows()],
               'U1':[[str(c) for c in row] for row in U1.rows()], 'framing':framing}
        store.put(task,'longitude_jet',0,saved)
    else:
        X=PolynomialRing(QQ,'x').fraction_field()
        U0,U1=[matrix(X,saved[name]) for name in ('U0','U1')]
    U0,U1=U0.apply_map(transport),U1.apply_map(transport)
    reference=json.loads((ROOT/'aj/data/six_three_classical_intertwiner_e73f723f3cb3a27b.json').read_text())
    ZR=PolynomialRing(QQ,'z'); z=ZR.gen()
    expected=matrix(F,[[F(ZR(c)(z=u+1/u)) for c in row] for row in reference['classical_U']])
    assert U0==expected
    print('PASS diagram longitude jet; classical matrix binding',round(time.time()-started,2),flush=True)
    # Work with (v-v^-1) times the Green identity, so specialization is regular.
    # q=t^-4=1+4h, v=t^-2=1+2h, h=t+1. d is the fixed order six.
    d=6; Z=u+1/u-s-1/s; Z1=-4*(d+1)*(s-1/s)
    R0=vector(F,[F(c)*(s-1/s)**2 for c in classical['ordinary_R']])
    current0=Z*R0
    kp=(u-s)/(1-s*u); km=(1-s*u)/(u-s)
    kp1=2*kp-4*(d+1)*s/(1-s*u)+4*(d+2)*s*u*(u-s)/(1-s*u)**2
    km1=2*km-4*(d+1)*s*u/(u-s)+4*(d+2)*s*(1-s*u)/(u-s)**2
    # Relative inverse-kernel factors, expanded exactly to first order.
    relative=[]
    for i in range(d+1):
        a,b=F(1),F(0)
        for h in range(i+1,d+1):
            c=Z; e=-4*(h+1)*(s-1/s)
            a,b=a*c,b*c+a*e
        relative.append((a,b))
    coefficients=[]
    for rows in candidate['candidate']:
        coefficients.append((sum(K(c)*s**j for e,j,c in rows),
                             sum(4*e*K(c)*s**j for e,j,c in rows)))
    target0=(u-1/u)*sum(a*c for (a,b),(c,e) in zip(coefficients,relative))
    target1=(u-1/u)*sum(b*c+a*e for (a,b),(c,e) in zip(coefficients,relative))
    e0=vector(F,[1]+[0]*6)
    operator=(kp+km)*matrix.identity(F,7)-U0
    assert operator*current0==target0*e0
    known=operator*(Z1*R0)+(kp1+km1)*current0+4*u*(kp-km)*current0.apply_map(lambda c:c.derivative(u))-U1*current0
    rhs=target1*e0-known
    H=read_operator('C')
    hrev=sum(F(c)*s**j*Z**(4-i) for i,j,e,c in H['coefficients'])
    corrections=[-(u-1/u)*Z**(2-i)*hrev*e0 for i in range(2)] if adjust_factor else []
    solution=None
    for degree in range(classical['degree'],max_degree+1):
        specs=[(j,h) for h in range(1,degree+1) for j in range(7)]
        columns=[Z*(u**h-u**-h)*operator.column(j) for j,h in specs]
        columns+=corrections
        denominator=lcm([c.denominator() for col in columns+[rhs] for c in col])
        polys=[[P(c*denominator) for c in col] for col in columns+[rhs]]
        height=1+max(c.degree() for col in polys for c in col)
        A=matrix(K,[[col[j][h] for col in polys[:-1]] for j in range(7) for h in range(height)])
        b=vector(K,[polys[-1][j][h] for j in range(7) for h in range(height)])
        print('first-jet current support',degree,'system',A.dimensions(),round(time.time()-started,2),flush=True)
        try: solution=A.solve_right(b)
        except ValueError:
            store.put(task,'search',degree,{'support':degree,'consistent':False})
            continue
        R1=vector(F,7)
        for c,(j,h) in zip(solution,specs):R1[j]+=c*(u**h-u**-h)
        adjustment=sum((c*col for c,col in zip(solution[len(specs):],corrections)),vector(F,7))
        assert operator*(Z*R1)+adjustment==rhs
        break
    result={'schema':'six-three-fixed-Green-first-jet-v1','task':task,
            'candidate_sha256':digest(candidate),'classical_sha256':digest(classical),
            'source_sha256':source,'modulus':'(t+1)^2','diagram_jet':saved,
            'first_jet_current_found':solution is not None,
            'left_factor_first_derivative_adjustment_allowed':adjust_factor,
            'searched_support':[classical['degree'],degree],
            'generic_quantum_peripheral_membership_proved':False,
            'actual_C_annihilation_proved':False,'elapsed_seconds':time.time()-started}
    if solution is not None:
        result.update({'R0':list(map(str,R0)),'R1':list(map(str,R1)),
                       'scaled_current':'S=(z-q^(d+1)s-q^(-d-1)/s)*(R0+(t+1)R1)',
                       'exact_interior_identity_mod_t_plus_one_squared':True,
                       'finite_support_boundary_certificate_checked':False})
        if adjust_factor:
            result['left_factor_first_derivative_adjustment']=list(map(str,solution[len(specs):]))
    elif diagnose and not adjust_factor:
        result['rational_specialization_certificate']=rational_specialization_certificate(operator,rhs,Z)
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('six_three_Green_first_jet',result),flush=True)
    return result


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--adjust-factor',action='store_true')
    parser.add_argument('--max-degree',type=int,default=12)
    parser.add_argument('--rational-diagnosis',action='store_true')
    args=parser.parse_args()
    run(args.max_degree,args.adjust_factor,args.rational_diagnosis)
