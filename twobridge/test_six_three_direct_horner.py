"""Replay the same matrix-free Horner engine on independent 4_1 fusion data."""
import json
from sage.all import GF,PolynomialRing
from trefoil_pipeline import ROOT
from relative_fusion import R as exact_field
from six_three_direct_unboiled import direct_horner

record=json.loads((ROOT/'aj/data/figure_eight_formal_fused_residual_95527372ef1633ea.json').read_text())
field=GF(1000003);A=field(2);FP=PolynomialRing(field,'M');F=FP.fraction_field();M=F.gen()
Y=PolynomialRing(F,'y');y=Y.gen();xm=-(M+1/M)
def coeff(text):
    f=exact_field(text)
    ev=lambda p:sum(field(c)*A**i for i,c in p.dict().items())
    return ev(f.numerator())/ev(f.denominator())
kernels={}
for name in ('U','V'):
    for j in range(3):
        raw=record['relative_kernels'][f'{name}:{j}']['polynomial']
        kernels[name,j]=sum((coeff(c)*xm**(a+b)*y**d for a,b,d,c in raw),Y(0))*(-A**3)**(-record['surface_framing_exponents'][name])
rows={}
for j in range(4):
    def slide(name):return sum((field(c)*A**e*xm**a*y**b for e,a,b,c in record['slide_reconstructions'][f'{name}:{j}']),Y(0))
    p=slide('right')-slide('left');rows[3+j]=p/p.leading_coefficient()
coefficients=[sum(F(c)*A**(-4*(e-j))*M**(2*j) for b,j,e,c in record['stored_operator_coefficients'] if b==i) for i in range(4)]
w,_=direct_horner(coefficients,kernels,rows,A,F,M,rank=3)
assert not w
bad=list(coefficients);bad[0]+=1
w,_=direct_horner(bad,kernels,rows,A,F,M,rank=3)
assert w==1
print('PASS fixed-operator Horner on independent exact 4_1 fusion kernels; coefficient corruption rejected')
