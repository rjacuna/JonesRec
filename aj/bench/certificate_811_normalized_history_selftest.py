"""Check source-history reconstruction and reject a mutated elimination history."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sage.all import QQ,PolynomialRing
from certificate_811_target_source_sparse_solve import solve_from_history
from monic_fraction_units import normalize_fraction_units as norm
P=PolynomialRing(QQ,['v','N']);F=P.fraction_field();v,n=map(F,P.gens())
pivots=[dict(row=2,column=1,value=F(5),tail={0:F(6),2:F(9)},history=[]),dict(row=1,column=2,value=F(-2)/5,tail={0:F(2)/5},history=[(2,F(3)/5)]),dict(row=0,column=0,value=F(2),tail={},history=[(2,F(1)/5),(1,F(-3))])]
original=[[2,1,3,11],[4,3,5,13],[6,5,9,17]]
expected=[(v+n)/(v*n+1),1/(v-n),v/(n+1)]
target=[norm(sum(expected[i]*original[i][j] for i in range(3))) for j in range(4)]
actual=solve_from_history(pivots,target[:3],F.zero(),norm)
assert actual==expected
assert all(x.denominator().leading_coefficient()==1 for x in actual)
assert [norm(sum(actual[i]*original[i][j] for i in range(3))) for j in range(4)]==target
bad=[dict(p) for p in pivots];bad[2]['history']=[(2,F(1)/5),(1,F(-2))]
wrong=solve_from_history(bad,target[:3],F.zero(),norm)
assert any(sum(wrong[i]*original[i][j] for i in range(3))!=target[j] for j in range(4))
print({'normalized_symbolic_history_replay':True,'coefficient_mutations_rejected':1})
