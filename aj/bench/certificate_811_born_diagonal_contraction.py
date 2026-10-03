"""Bounded exact QQ diagonal physical contraction modulo actual upper rows.
Run with aj/memory_guard.py and Sage. Coefficient evidence only, never Ann.
"""
import hashlib
import json
from pathlib import Path
from sage.all import QQ, PolynomialRing
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
PINS={
 'actual_physical_e0_pullback_char0_recipe.json':'2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff',
 'actual_integrated_second_face_source_recipe_selected_row3.json':'98d53c266e064b65d489c754e1d430cd38f7dab1e0b9271079a75eba2731bd93',
 'actual_integrated_terminal_two_first_cleared_recipe_char0.json':'0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4'}

def main():
 data={};sources=[]
 for name,pin in PINS.items():
  p=OUT/name;b=p.read_bytes()
  if hashlib.sha256(b).hexdigest()!=pin:raise ValueError('source changed: '+name)
  data[name]=json.loads(b);sources.append(dict(path=str(p),sha256=pin))
 P=PolynomialRing(QQ,['v','N']);K=P.fraction_field();v,N=map(K,P.gens())
 def poly(terms,role):
  a=K(0)
  for e,n,d in terms:
   if role=='diagonal':
    if len(e)!=3:raise ValueError('diagonal variables differ')
    exponent=(e[0],e[1]+2*e[2])
   elif role=='geometry':
    if len(e)!=5 or any(e[2:]):raise ValueError('geometry depends on local indices')
    exponent=tuple(e[:2])
   elif role=='constraint':
    if len(e)!=3:raise ValueError('constraint variables differ')
    exponent=tuple(e[:2]) # literal first index X1=1
   else:raise ValueError(role)
   a+=QQ(n)/QQ(d)*v**exponent[0]*N**exponent[1]
  return a
 def frac(x,role):return poly(x['numerator'],role)/poly(x['denominator'],role)
 raw=data['actual_physical_e0_pullback_char0_recipe.json']['original_bare_born_D11_row0_pairs']
 if sorted(x['column'] for x in raw)!=list(range(11)) or any(x.get('row',0)!=0 for x in raw):raise ValueError('original D11 layout differs')
 D=[K(0)]*11
 for x in raw:D[x['column']]=frac(x,'diagonal')
 geometry=[[K(0) for _ in range(8)] for _ in range(11)]
 for x in data['actual_integrated_second_face_source_recipe_selected_row3.json']['terminal']['original_pointwise_embedding44x16']['entries']:
  if x['row']%4==0 and x['column']%2==0:geometry[x['row']//4][x['column']//2]=frac(x,'geometry')
 original=[sum((D[i]*geometry[i][a] for i in range(11)),K(0)) for a in range(8)]
 gamma=-(v**2-1)*(v**10*N**4-1)**2*(v**2*N**2+1)*(v**4*N**2+1)/(v**17*N**8*(v**4*N**2-1)**2*(v**6*N**4-1))
 c=-(v**6*N**4-1)/(v**5*N**4*(v**2-1));m=(v**6*N**4-1)/(v**9*N**6)
 prefix=[c,m,K(0),c,m,K(0),K(0),v**2*N**2*(v**2-1)/(v**6*N**4-1)]
 target=[gamma*x for x in prefix]
 old=data['actual_integrated_terminal_two_first_cleared_recipe_char0.json'];G=[[K(0) for _ in range(8)] for _ in range(2)]
 for x in old['scalar_constraints2x8']['entries']:G[x['row']][x['column']]=frac(old['literal_fraction_catalog'][x['fraction_id']],'constraint')
 if G[0][0]!=1 or G[1][3]!=1 or G[1][0]!=0 or G[0][3]!=0:raise ValueError('unit pivots0/3 differ')
 delta=[a-b for a,b in zip(original,target)];multipliers=[delta[0],delta[3]]
 residual=[delta[a]-sum((multipliers[r]*G[r][a] for r in range(2)),K(0)) for a in range(8)]
 if any(residual):raise ArithmeticError('stored diagonal contraction does not agree modulo upper constraints: '+str([i for i,x in enumerate(residual) if x]))
 def encpoly(p):return [[list(map(int,e)),str(q.numerator()),str(q.denominator())] for e,q in sorted(P(p).dict().items())]
 def encode(f):return dict(numerator=encpoly(f.numerator()),denominator=encpoly(f.denominator()))
 result=dict(schema='actual.born.diagonal.contraction.modulo.two.upper.constraints.v1',variables=['v','N'],sources=sources,
  identity='D11row0(Y=N^2)*terminalIncident11x8 - gamma*prefixRow8 = multiplier0*Gscalar0(X1=1) + multiplier1*Gscalar1(X1=1)',
  original_diagonal_row11=[encode(f) for f in D],original_geometry11x8=[[encode(f) for f in row] for row in geometry],
  original_contracted_row8=[encode(f) for f in original],actual_target_row8=[encode(f) for f in target],
  original_constraint_rows2x8=[[encode(f) for f in row] for row in G],multipliers2=[encode(f) for f in multipliers],
  unit_pivots=[0,3],exact_QQ_coordinate_identities=8,
  multiplier_factored=[str(f.factor()) for f in multipliers],
  maximum_multiplier_polynomial_terms=max(len(f.numerator().dict()) for f in multipliers),
  actual_source_binding_required='BornDiagonalPhysical.actual_upper_contraction + BornUpperConstraints.actual_upper_constraints; only after kernel coefficient binding',
  coefficient_kernel_complete=False,source_contraction_kernel_complete=False,ann_all_proved=False)
 destination=OUT/'actual_born_diagonal_contraction_modulo_upper2.json'
 if destination.exists():raise ValueError('preserve completed coefficient result')
 destination.write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(dict(path=str(destination),sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),identities=8,multipliers=result['multiplier_factored'],ann_all_proved=False)),flush=True)

if __name__=='__main__':main()
