"""Compare the jet formulas with independent generic expressions and data."""
from sage.all import QQ, PolynomialRing
from six_three_green_first_jet import longitude_jet
from quantum_longitude import K, t, x, SlideReducer
from skein_store import Store
from trefoil_pipeline import DEFAULT_DB, polynomial
from six_three_trace_inputs import RUN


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
