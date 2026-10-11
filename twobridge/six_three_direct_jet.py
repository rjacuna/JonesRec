"""Actual fixed H-unboiled P12 on empty, modulo (t+1)^2 over Q(M).

Use first derivatives of the actual peripheral and slide diagrams. The
parallel-core derivative is linear in the number of parallel copies, which
is checked against the independent two-copy diagrams. This is a first jet,
not the full quantum certificate.
"""
import hashlib,json,time
from pathlib import Path
from sage.all import QQ,PolynomialRing,matrix,vector
from bracket_first_jet import R as BR
from k811_longitude_first_jet import product_jet
from le_geometry import peripheral
from slide_geometry import slide
from six_three_unboil import K as QX
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def run():
    started=time.time();store=Store(DEFAULT_DB)
    operator=json.loads((ROOT/'aj/data/six_three_unboil_8e74e05bc0437ba5.json').read_text())
    sources={name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
             for name in ('six_three_direct_jet.py','bracket_first_jet.py','k811_longitude_first_jet.py','le_geometry.py','slide_geometry.py')}
    design={'schema':'six-three-fixed-P12-actual-empty-first-jet-v1','operator_sha256':digest(operator),'sources':sources,'presentation':[13,5]}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:return old
    print('DIRECT JET TASK',task,flush=True)
    curves=dict(zip(('left','right'),slide(13,5)))
    curves.update({'U':peripheral(13,5,0)[0],'V':peripheral(13,5,1)[0]})
    X=PolynomialRing(QQ,'x');K=X.fraction_field();xx=K.gen();Y=PolynomialRing(K,'y');y=Y.gen()
    def poly(p):return sum(K(c)*xx**a*y**b for (a,b),c in p.dict().items())
    def jet(name,j):
        saved=store.get(task,'diagram_jet',f'{name}:{j}')
        if saved is None:
            a,b=product_jet(curves[name],j);saved={'zero':str(a),'first':str(b)}
            store.put(task,'diagram_jet',f'{name}:{j}',saved)
        print('DIAGRAM JET',name,j,flush=True)
        return tuple(poly(BR(saved[key])) for key in ('zero','first'))
    raw={};framing={}
    for name in curves:
        p0,p1=jet(name,0);q0,q1=jet(name,1);r0,r1=jet(name,2)
        if q0!=p0*y or r0!=p0*y*y or r1!=p1*y*y+2*y*(q1-y*p1):raise ValueError('parallel first-jet identity failed')
        raw[name]=(p0,p1,q1-y*p1)
        w=p1(x=-2,y=-2)/6
        if w.denominator()!=1:raise ValueError('nonintegral diagram framing')
        framing[name]=int(w)+(name=='V')
    r0=raw['right'][0]-raw['left'][0];r1=raw['right'][1]-raw['left'][1];hr=raw['right'][2]-raw['left'][2]
    rows={}
    for j in range(12):
        a=r0*y**j;b=r1*y**j+(j*y**(j-1)*hr if j else 0);n=7+j
        if a.degree()!=n or b.degree()>n:raise ValueError('unexpected slide jet degree')
        c0,c1=a[n],b[n];rows[n]=(a/c0,b/c0-c1*a/c0**2)
    def reduce(a,b):
        while max(a.degree(),b.degree())>=7:
            n=max(a.degree(),b.degree());r,s=rows[n];c,d=a[n],b[n]
            a-=c*r;b-=d*r+c*s
        return a,b
    FP=PolynomialRing(QQ,'M');F=FP.fraction_field();M=F.gen();xm=-(M+1/M);mu=-M;den=mu-1/mu
    def transport(c):return F(c.numerator()(xm))/F(c.denominator()(xm))
    traces={}
    for name in ('U','V'):
        p0,p1,h=raw[name];columns=[]
        for j in range(7):columns.append(reduce(p0*y**j,p1*y**j+(j*y**(j-1)*h if j else 0)))
        zero=matrix(F,7,7,lambda i,j:transport(columns[j][0][i]))
        first=matrix(F,7,7,lambda i,j:transport(columns[j][1][i]))+3*framing[name]*zero
        traces[name]=(zero,first)
    U0,U1=traces['U'];V0,V1=traces['V']
    D0=(-V0-U0/mu)/den;D1=(-V1+V0-U1/mu)/den
    E0=-D0;E1=-D1+2*(M+1/M)/(M-1/M)*D0
    coefficient_jets=[]
    for text in operator['recovered_monic_coefficients']:
        f=QX(text)
        def evaluate(p,derivative=False):
            grouped={}
            for (i,j),c in p.dict().items():grouped[2*j]=grouped.get(2*j,QQ(0))+c*(4*i if derivative else 1)
            return F(FP(grouped))
        n,d=evaluate(f.numerator()),evaluate(f.denominator());nn,dd=evaluate(f.numerator(),True),evaluate(f.denominator(),True)
        if not d:raise ValueError('unboiled coefficient has a q=1 pole')
        coefficient_jets.append((n/d,(nn*d-n*dd)/d**2))
    v0=vector(F,[1]+[0]*6);v1=vector(F,7);out0=vector(F,7);out1=vector(F,7)
    for i,(a,b) in enumerate(coefficient_jets):
        out0+=a*v0;out1+=b*v0+a*v1
        store.put(task,'orbit_jet',i,{'zero':list(map(str,v0)),'first':list(map(str,v1))})
        v0,v1=E0*v0,E0*v1+E1*v0+E0*v0.apply_map(lambda c:2*M*c.derivative())
        print('DIRECT JET ORBIT',i,flush=True)
    result={'task':task,'design':design,'residual_zero':list(map(str,out0)),'residual_first':list(map(str,out1)),
            'zero':not any(out0) and not any(out1),'identity_modulo_t_plus_one_squared':not any(out0) and not any(out1),
            'framing':framing,'generic_quantum_identity_proved':False,'actual_J_annihilation_proved':False,
            'elapsed_seconds':time.time()-started}
    store.put(task,'result',0,result);print('SAVED',immutable_export('six_three_direct_jet',result),flush=True)
    return result

if __name__=='__main__':run()
