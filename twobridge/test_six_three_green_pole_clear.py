"""Replay the actual first-order current and check its stored H right factor."""
import json
from sage.all import QQ,PolynomialRing,LaurentPolynomialRing,matrix,vector
from six_three_green_pole_clear import ore_product,reciprocal_polynomial
from six_three_unboil import read_operator
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB

receipt=json.loads((ROOT/'aj/data/six_three_Green_pole_clear_6b5957243b2e14de.json').read_text())
K=PolynomialRing(QQ,'s').fraction_field();s=K.gen();P=PolynomialRing(K,'z')
saved=Store(DEFAULT_DB).get(receipt['task'],'reciprocal_system',0)
A=matrix(P,saved['matrix']);b=vector(P,saved['target'])
r=vector(P,receipt['R1_reciprocal_polynomials'])
assert A*r==b
bad=vector(P,r);bad[0]+=1
assert A*bad!=b
UR=PolynomialRing(K,'u');F=UR.fraction_field();u=F.gen()
assert reciprocal_polynomial(u**3+u**-3+2,P)==P.gen()**3-3*P.gen()+2
try:reciprocal_polynomial(u+2/u,P)
except ValueError:pass
else:raise AssertionError('nonreciprocal expression accepted')

ring=LaurentPolynomialRing(QQ,names=('q','s'));q,ss=ring.gens()
candidate=json.loads((ROOT/'aj/data/six_three_PChat_unboiling_candidate_fcea76fa3538d7ba.json').read_text())
decode=lambda rows:{i:sum(ring(c)*q**e*ss**j for e,j,c in row) for i,row in enumerate(rows)}
P0=decode(candidate['candidate']);R=decode(candidate['left_factor'])
Hrecord=read_operator('C')
assert digest(Hrecord)==candidate['H_sha256']
H={i:sum(ring(c)*q**e*ss**j for b,j,e,c in Hrecord['coefficients'] if b==i) for i in range(5)}
assert ore_product(R,H,ring)==P0
squared=ore_product(P0,P0,ring)
assert squared==ore_product(ore_product(P0,R,ring),H,ring)
saved_operator=Store(DEFAULT_DB).get(receipt['task'],'operator',0)
assert squared==decode(saved_operator)
print('PASS exact order-twelve Ore product with stored H right factor; generic first-jet current replay; corruption rejected')
