"""8_11 quantum longitude matrix modulo (t+1)^2, with q=t^-4.

This computes an actual first Taylor jet from framed skein diagrams. It
is not the untruncated quantum matrix. The generic inverse identity is
checked over Q(x)[mu]/(mu^2-x*mu+1), not just at sampled meridians.

sage -python twobridge/k811_longitude_first_jet.py --compute
sage -python twobridge/k811_longitude_first_jet.py --check
"""
import argparse,json,time
from pathlib import Path
from sage.all import QQ,PolynomialRing,matrix,identity_matrix,vector
from bracket_first_jet import R,x,y,jet
from le_geometry import F,as_curve,peripheral
from slide_geometry import slide
ROOT=Path(__file__).resolve().parents[1]
TARGET=ROOT/'aj/data/k811_longitude_first_jet.json'

# Parallel y-copies lie in a collar disjoint from the curves at height 1/2.
def basis(k):
 return [as_curve([(F(1,4)-F(i,1000),F(1,4)-F(i,1000),F(1,2)),(F(23,4)+F(i,1000),F(1,4)-F(i,1000),F(1,2)),(F(23,4)+F(i,1000),F(7,4)+F(i,1000),F(1,2)),(F(1,4)-F(i,1000),F(7,4)+F(i,1000),F(1,2))],i+1) for i in range(k)]

def product_jet(curve,k):return jet([as_curve(curve)]+basis(k))

def compute_inputs():
    st=time.time()
    left,right=slide(27,17)
    a0,a1=product_jet(left,0);b0,b1=product_jet(right,0);r0,r1=b0-a0,b1-a1
    ak0,ak1=product_jet(left,1);bk0,bk1=product_jet(right,1);hr=(bk1-ak1)-r1*y
    for curve in (left,right):
     p0,p1=product_jet(curve,0);q0,q1=product_jet(curve,1);s0,s1=product_jet(curve,2)
     assert q0==p0*y and s0==p0*y*y
     assert s1==p1*y*y+2*y*(q1-y*p1)
    print('PASS parallel-cable first-jet identity',flush=True)
    X=PolynomialRing(QQ,'x');xx=X.gen();Y=PolynomialRing(X.fraction_field(),'y');yy=Y.gen()
    def ypoly(p):return Y(sum(c*xx**a*yy**b for (a,b),c in p.dict().items()))
    rr0,rr1,hrr=map(ypoly,(r0,r1,hr));rows={}
    for k in range(50):
     p0=rr0*yy**k;p1=rr1*yy**k+(k*yy**(k-1)*hrr if k else 0)
     degree=14+k;assert p0.degree()==degree and p1.degree()<=degree
     c0,c1=p0[degree],p1[degree]
     rows[degree]=(p0/c0,p1/c0-c1*p0/c0**2)
    def reducejet(p0,p1):
     p0,p1=ypoly(p0),ypoly(p1)
     while max(p0.degree(),p1.degree())>=14:
      d=max(p0.degree(),p1.degree());a,b=rows[d];c0,c1=p0[d],p1[d]
      p0-=c0*a;p1-=c1*a+c0*b
     return p0,p1
    raw=[]
    for slope in (0,1):
     curve=peripheral(27,17,slope)[0]
     p0,p1=product_jet(curve,0);q0,q1=product_jet(curve,1)
     assert q0==p0*y;hc=q1-y*p1
     w=p1(x=-2,y=-2)/6;assert w in QQ and w.denominator()==1
     print('peripheral',slope,'writhe',w,'jet computed seconds',time.time()-st,flush=True)
     mats=[]
     for j in range(14):
      c0=p0*y**j;c1=p1*y**j+(j*y**(j-1)*hc if j else 0)
      z0,z1=reducejet(c0,c1);mats.append((z0,z1))
     mat0=matrix(X.fraction_field(),14,14,lambda i,j:mats[j][0][i]);mat1=matrix(X.fraction_field(),14,14,lambda i,j:mats[j][1][i])
     raw.append((mat0,mat1,w))
    return raw,rows

def delta(c):
    mu=c.parent().gen();den=mu-1/mu;p=c.lift();a,b=p[0],p[1]
    return (c.parent()(a.derivative())+c.parent()(b.derivative())*mu)*2*den+2*c.parent()(b)*mu


def build(raw):
    K=raw[0][0].base_ring();xx=K.gen();P=PolynomialRing(K,'mu');u=P.gen()
    C=P.quotient(u*u-xx*u+1,'mu');mu=C.gen();den=mu-1/mu
    U0,V0=[raw[i][0].change_ring(C) for i in (0,1)]
    U1=(raw[0][1]+3*raw[0][2]*raw[0][0]).change_ring(C)
    V1=(raw[1][1]+3*(raw[1][2]+1)*raw[1][0]).change_ring(C)
    D0=(-V0-U0/mu)/den;T0=(mu*U0+V0)/den
    # Outward boundary orientation: V=t^-1(mu L+mu^-1 L^-1).
    D1=(-V1+V0-U1/mu)/den;T1=(mu*U1+V1-V0)/den
    I=identity_matrix(C,14)
    assert D0*T0==I
    assert D1*T0+D0*T1+D0*T0.apply_map(delta)==0
    # Delta_(N-1) has shift ratio -(t^-2 M-t^2 M^-1)/(M-M^-1).
    ratio1=2*(mu+1/mu)/den
    E0=-D0;E1=-D1+ratio1*D0
    return D0,D1,T0,T1,E0,E1


def krylov_audit(E0,E1):
    C=E0.base_ring();v0=vector(C,[1]+[0]*13);v1=vector(C,14);a=[];b=[]
    for j in range(14):
        a.append(v0);b.append(v1)
        v0,v1=E0*v0,E0*v1+E1*v0+E0*v0.apply_map(delta)
    def at(c):
        p=c.lift();return p[0](-QQ(5)/2)-2*p[1](-QQ(5)/2)
    C0=matrix(C,a).transpose().apply_map(at);C1=matrix(C,b).transpose().apply_map(at)
    left=C0.left_kernel().basis_matrix();right=C0.right_kernel().basis_matrix().transpose()
    defect=left*C1*right
    assert C0.rank()==12 and defect.rank()==1
    assert left*(E0.apply_map(at)+64*identity_matrix(QQ,14))*C1*right==0
    return {'meridian_eigenvalue':'2','classical_cyclic_rank':12,
            'first_order_defect_rank':1,'generic_cyclic_rank_lower_bound':13,
            'generic_cyclic_rank_upper_bound':14,
            'generic_rank_exactly_13_proved':False,
            'defect_h_coefficient':[[str(c) for c in row] for row in defect.rows()],
            'classical_cokernel_longitude_eigenvalue':'-64'}


def operator_jet_check(E0,E1,record=None):
    """Check only the first jet; this is not all-q annihilation/minimality."""
    import hashlib,sqlite3
    if record is None:
        database=ROOT/'out/jonesrec_ops.sqlite'
        with sqlite3.connect(database.as_uri()+'?mode=ro',uri=True) as db:
            source=db.execute('SELECT coeffs FROM ops WHERE id=401').fetchone()[0]
        sums={}
        for b,j,e,c in json.loads(source):
            a,d=sums.get((b,j),(0,0));sums[b,j]=(a+c,d+(e-j)*c)
        record={'operator_id':401,'source_coefficients_sha256':hashlib.sha256(source.encode()).hexdigest(),
                'database_to_Q':'q^e*x_store^j = q^(e-j)*Q^j; x_store=q^(N-1)',
                'coefficient_jets':[[b,j,a,d] for (b,j),(a,d) in sorted(sums.items()) if a or d],
                'generic_boundary_annihilation_mod_q_minus_1_squared':True,
                'all_q_annihilation_proved':False,'minimality_proved':False}
    C=E0.base_ring();P=C.cover_ring();u=P.gen();v0=vector(C,[1]+[0]*13);v1=vector(C,14)
    a=[];b=[]
    for j in range(14):
        a.append(v0);b.append(v1)
        v0,v1=E0*v0,E0*v1+E1*v0+E0*v0.apply_map(delta)
    w0=vector(C,14);w1=vector(C,14)
    for shift in range(14):
        p0=C(sum(c*u**(2*j) for bb,j,c,d in record['coefficient_jets'] if bb==shift))
        p1=C(sum(d*u**(2*j) for bb,j,c,d in record['coefficient_jets'] if bb==shift))
        w0+=p0*a[shift];w1+=4*p1*a[shift]+p0*b[shift]
    assert w0==0 and w1==0
    return record


def encode_rational(c):
    return {'numerator':[str(a) for a in c.numerator().list()],
            'denominator':[str(a) for a in c.denominator().list()]}
def encode_matrix(A):
    return [[[encode_rational(c.lift()[i]) for i in (0,1)] for c in row] for row in A.rows()]


def compute(compare_store=False):
    raw,rows=compute_inputs();mats=build(raw);audit=krylov_audit(*mats[-2:])
    record={'schema':'jonesrec.k811-quantum-longitude-first-jet.v1',
        'untruncated_quantum_matrix_computed':False,'exact_modulus':'h^2, h=t+1',
        'rank':14,'basis':['y^'+str(i) for i in range(14)],
        'meridian_cover':'Q(x)[mu]/(mu^2-x*mu+1)',
        'entry_encoding':'a(x)+b(x)*mu; each rational coefficient has numerator/denominator arrays',
        'Jones_coordinates':'q=t^-4, mu=-M, x=-(M+M^-1), sigma(M)=t^-2*M',
        'q_first_jet':'q-1=4*h modulo h^2; divide E_h coefficient by 4',
        'framing':'peripheral slope (1,s) has evaluator framing -s; component blackboard writhes -9,-10',
        'normalization':'E=D_skein/[-(t^-2*M-t^2*M^-1)/(M-M^-1)] for reduced Jones pairing',
        'matrices':{name:encode_matrix(A) for name,A in zip(('skein_L_0','skein_L_h','skein_Linverse_0','skein_Linverse_h','reduced_E_0','reduced_E_h'),mats)},
        'checks':['generic semilinear inverse modulo h^2','parallel-cable first-jet identity',
                  'classical cyclic rank and first-order defect at M=2'],
        'krylov':audit,
        'stored_Ahat_all_index_annihilation_or_minimality_proved':False}
    if compare_store:record['stored_operator_jet']=operator_jet_check(*mats[-2:])
    TARGET.write_text(json.dumps(record,separators=(',',':'))+'\n')
    print('Saved',TARGET);print('PASS generic quantum inverse; first-order cyclic defect has rank one')


def check():
    data=json.loads(TARGET.read_text());X=PolynomialRing(QQ,'x');xx=X.gen();K=X.fraction_field()
    P=PolynomialRing(K,'mu');u=P.gen();C=P.quotient(u*u-xx*u+1,'mu');mu=C.gen()
    def rat(d):return K(X([QQ(a) for a in d['numerator']]))/X([QQ(a) for a in d['denominator']])
    def dec(name):return matrix(C,[[C(rat(c[0]))+mu*C(rat(c[1])) for c in row] for row in data['matrices'][name]])
    D0,D1,T0,T1,E0,E1=[dec(name) for name in ('skein_L_0','skein_L_h','skein_Linverse_0','skein_Linverse_h','reduced_E_0','reduced_E_h')]
    assert D0*T0==identity_matrix(C,14)
    assert D1*T0+D0*T1+D0*T0.apply_map(delta)==0
    assert E0==-D0 and E1==-D1+2*(mu+1/mu)/(mu-1/mu)*D0
    assert krylov_audit(E0,E1)==data['krylov']
    if 'stored_operator_jet' in data:
        operator_jet_check(E0,E1,data['stored_operator_jet'])
        print('PASS stored operator 401 boundary annihilation modulo (q-1)^2, generically')
    print('PASS saved first-jet matrices and generic inverse; cyclic defect rank one')


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--compute',action='store_true');p.add_argument('--check',action='store_true');p.add_argument('--compare-store',action='store_true');args=p.parse_args()
    if args.compute:compute(args.compare_store)
    if args.check or not args.compute:check()
