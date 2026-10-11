"""Check the new boundary checker against the independent 5_2 certificate."""
import json
from sage.all import QQ,GF,PolynomialRing,matrix
from six_three_modular_newton import boundaries
from newton_trace_intertwiner import NewtonTraceSystem
from trefoil_pipeline import ROOT

record=json.loads((ROOT/'aj/data/twist52_C_trace_solution_1533e619eb16967f.json').read_text())
T=PolynomialRing(QQ,'t').fraction_field();t=T.gen()
PS=PolynomialRing(T,'s');KS=PS.fraction_field()
field=GF(1000003);a=field(2)
def coefficient(c):
    c=T(c)
    def ev(p):return sum(field(v)*a**i for i,v in p.dict().items())
    return ev(c.numerator())/ev(c.denominator())
P=PolynomialRing(field,'s');K=P.fraction_field();s=K.gen()
def rational(c):
    c=KS(c)
    return K(P([coefficient(v) for v in c.numerator()]))/P([coefficient(v) for v in c.denominator()])
Z=PolynomialRing(T,'z');U0=matrix(Z,record['U_polynomial_in_z'])
UZ=PolynomialRing(field,'z');U=U0.apply_map(lambda c:UZ([coefficient(v) for v in c]))
Uj=[matrix(K,4,4,lambda i,j:U[j,i][h]) for h in range(record['degree_U']+1)]
H=list(map(rational,record['operator_coefficients']))
system=NewtonTraceSystem(Uj,H,a**-4,a**-2,s)
F=matrix(K,[[rational(c) for c in row] for row in record['embedding_A']])
assert system.residual(F)==0
initial=[(-a**2-a**-2)**j for j in range(4)]
seeds=list(map(coefficient,record['initial_scalar']))
assert boundaries(system,F,initial,seeds)==list(range(5))
bad=matrix(K,F);bad[1,0]+=1
assert system.residual(bad)!=0
try:boundaries(system,F,initial,[seeds[0],seeds[1]+1])
except ValueError:pass
else:raise AssertionError('corrupted scalar seed accepted')
print('PASS independent 5_2 rational intertwiner and all five zero-extension boundaries; corrupted seed rejected')
