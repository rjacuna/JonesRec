"""Recover and independently replay a known 4_1 quantum Green certificate."""
import json
from sage.all import QQ,GF,PolynomialRing,matrix,vector,prod
from six_three_modular_green import search
from quantum_longitude import K as TX
from trefoil_pipeline import ROOT

record=json.loads((ROOT/'aj/data/figure_eight_C_peripheral_certificate_146c246169b48b7f.json').read_text())
field=GF(1000003);a=field(2);q=a**-4;v=a**-2
X=PolynomialRing(field,'z');z=X.gen()
def transport(c):
    c=TX(c)
    def sub(p):
        assert all(j%2==0 for i,j in p.dict())
        return sum(field(c)*a**i*(z+2)**(j//2) for (i,j),c in p.dict().items())
    return X(sub(c.numerator())/sub(c.denominator()))
U=matrix(X,[[transport(c) for c in row] for row in record['input_U']])
trace={'design':{'prime':1000003,'parameter':2},'q':int(q),'v':int(v),
       'U':[[str(c) for c in row] for row in U.rows()],
       'H_coefficients':[[i,j,int(field(c)*a**e)] for i,rows in enumerate(record['operator_coefficients']) for e,j,c in rows]}
cert=search(trace,max_left_order=0,max_degree=8)
assert cert is not None
KS=PolynomialRing(field,'s').fraction_field();s=KS.gen()
UP=PolynomialRing(KS,'u');F=UP.fraction_field();u=F.gen()
ZP=PolynomialRing(KS,'z');zz=ZP.gen();d=cert['operator_order'];b=q**(d+1)*s
Z=u+1/u-b-1/b
R=vector(ZP,cert['current_reciprocal_polynomials'])
S=vector(F,[Z*(u-1/u)*F(c(u+1/u)) for c in R])
UU=matrix(ZP,trace['U']).apply_map(lambda c:F(c(u+1/u)))
shift=lambda c,j:F(c).numerator()(q**j*u)/F(c).denominator()(q**j*u)
kp=v*(u-b)/(1-q*b*u);km=v*(1-b*u)/(u-q*b)
lhs=kp*S.apply_map(lambda c:shift(c,1))+km*S.apply_map(lambda c:shift(c,-1))-UU*S
operator=list(map(KS,cert['operator']))
alpha=[prod(u+1/u-q**(h+1)*s-q**(-h-1)/s for h in range(i+1,d+1)) for i in range(d+1)]
target=vector(F,[(u-1/u)*sum(c*p for c,p in zip(operator,alpha)),0,0])
assert lhs==target
assert lhs!=target+vector(F,[(u-1/u)*alpha[0],0,0])
print('PASS genuine-quantum fixed-H Green solve and independent rational identity replay; corrupted operator rejected')
