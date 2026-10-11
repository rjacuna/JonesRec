"""Compare the jet formulas with independent generic expressions and data."""
from sage.all import QQ, PolynomialRing
from six_three_green_first_jet import longitude_jet
from quantum_longitude import K, t, x, SlideReducer
from skein_store import Store
from trefoil_pipeline import DEFAULT_DB, polynomial
from six_three_trace_inputs import RUN
from k811_longitude_first_jet import product_jet
from le_geometry import peripheral
from slide_geometry import slide
from bracket_first_jet import y


U0,U1,w=longitude_jet()
store=Store(DEFAULT_DB)
def read(name,j):
    ref=store.get(RUN,'reconstruction',f'{name}:{j}')
    return polynomial(store.get(ref['task'],'result',0))
rows={7+j:read('right',j)-read('left',j) for j in range(6)}
raw=SlideReducer(7,rows).reduce(read('U',0))*(-K(t)**3)**(-w)
for j,c in enumerate(raw):
    assert K(c)(t=-1)==K(str(U0[j,0]))
    assert K(c).derivative(t)(t=-1)==K(str(U1[j,0]))
print('PASS diagram jet matches the independently reconstructed generic empty column')
for curve in [peripheral(13,5,0)[0],*slide(13,5)]:
    p0,p1=product_jet(curve,0)
    q0,q1=product_jet(curve,1)
    r0,r1=product_jet(curve,2)
    assert q0==p0*y and r0==p0*y*y
    assert r1==p1*y*y+2*y*(q1-y*p1)
print('PASS independent two-core longitude and slide jets match the parallel-core formula')

P=PolynomialRing(QQ,names=('t','s','u'));tt,s,u=P.gens();F=P.fraction_field()
tt,s,u=map(F,(tt,s,u));q=tt**-4;v=tt**-2;d=6
kp=v*(u-q**(d+1)*s)/(1-q**(d+2)*s*u)
km=v*(1-q**(d+1)*s*u)/(u-q**(d+2)*s)
kp0=(u-s)/(1-s*u);km0=(1-s*u)/(u-s)
kp1=2*kp0-4*(d+1)*s/(1-s*u)+4*(d+2)*s*u*(u-s)/(1-s*u)**2
km1=2*km0-4*(d+1)*s*u/(u-s)+4*(d+2)*s*(1-s*u)/(u-s)**2
assert kp(t=-1)==kp0 and km(t=-1)==km0
assert kp.derivative(tt)(t=-1)==kp1 and km.derivative(tt)(t=-1)==km1
assert (q*u).derivative(tt)(t=-1)==4*u
print('PASS exact generic forward/backward kernel ratios and meridian shift derivatives')

if __name__=='__main__':
    import sys,json
    from sage.all import matrix,vector
    if len(sys.argv)>1:
        cert=json.load(open(sys.argv[1]))['rational_specialization_certificate']
        RF=PolynomialRing(QQ,'u').fraction_field()
        A=matrix(RF,cert['specialized_matrix']);b=vector(RF,cert['specialized_target'])
        r=vector(RF,cert['R1'])
        assert A.det()==RF(cert['determinant'])!=0
        assert A*r==b
        actual=[i for i,c in enumerate(r) if len(c.denominator().dict())>1]
        assert actual==[x['coordinate'] for x in cert['nonmonomial_denominators']]
        assert len(actual)==7
        bad=vector(RF,r);bad[0]+=1
        assert A*bad!=b
        print('PASS replayed unique rational current, seven non-Laurent denominators; corruption rejected')
