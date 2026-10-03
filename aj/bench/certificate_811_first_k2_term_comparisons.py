"""Compare original scalar terms with uncancelled source/flux/basis products.

No first-interior guard is used. Producers are untrusted; every comparison
is a reflected polynomial cross product checked by the Lean kernel.
"""
import hashlib,json,re
from pathlib import Path
from certificate_811_lean_quotient import polynomial
from certificate_lean_original_readback import add,mul,decode,source_polynomial
ROOT=Path(__file__).resolve().parents[2]
SRC=ROOT/'out/holonomic_source/parallel_811/fullincident_boundary13_quotient_portable.json'
FLUX=ROOT/'out/holonomic_source/parallel_811/actual_integrated_first_k2_two_incident_flux_factors.json'
REC=ROOT/'out/holonomic_source/parallel_811/actual_integrated_first_k2_two_incident_recipe.json'
OUT=ROOT/'lean/JonesRec/Holonomic/FirstK2TermComparisons811.lean'
class E:
 def __init__(self,t,m,d):self.t,self.m,self.d=t,m,d
 def __mul__(self,o):return E(f'(.mul {self.t} {o.t})',self.m*o.m,tuple(a+b for a,b in zip(self.d,o.d)))
 def __add__(self,o):return E(f'(.add {self.t} {o.t})',self.m+o.m,tuple(max(a,b) for a,b in zip(self.d,o.d)))
 def __neg__(self):return const(-1)*self
 def __sub__(self,o):return self+-o
 def __pow__(self,n):return E(f'(.pow {self.t} {n})',self.m**n,tuple(a*n for a in self.d))
def const(n):return E(f'(.int ({n}))',abs(n),(0,)*4)
def times(*args):
 if len(args)==1:return args[0]
 mid=len(args)//2;return times(*args[:mid])*times(*args[mid:])
def raw(p):
 assert all(int(d)==1 and e[4]==0 for e,n,d in p)
 return E(polynomial(p,[0,1,3,2]),sum(abs(int(n)) for e,n,d in p),tuple(max((e[j] for e,n,d in p),default=0) for j in [0,1,3,2]))
def negfrac(f):return -f[0],f[1]
def prod(*fs):return times(*(f[0] for f in fs)),times(*(f[1] for f in fs))

def nonzero_proof(expression,definitions):
 """Emit only terminating compositional proofs of the retained products."""
 tokens=re.findall(r'\(|\)|\.\w+|-?\d+|[A-Za-z_][A-Za-z0-9_]*',expression)
 if ''.join(tokens)!=re.sub(r'\s+','',expression):raise ValueError('Unexpected denominator circuit syntax')
 position=0
 guards={'S','C','R1','H1','R2','H2','I2','YmN'}
 def token(expected=None):
  nonlocal position
  if position>=len(tokens):raise ValueError('Truncated denominator circuit')
  value=tokens[position];position+=1
  if expected is not None and value!=expected:raise ValueError('Unexpected denominator circuit token')
  return value
 def number():
  if tokens[position]=='(':
   token('(');value=int(token());token(')');return value
  return int(token())
 def walk():
  if re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*',tokens[position]):
   name=token()
   if name in guards:return f'(guard{name}_ne v N Y X h)'
   if name not in definitions:raise ValueError('Unknown denominator alias '+name)
   inner=nonzero_proof(definitions[name],definitions)
   return '(show eval ![v,N,Y,X] '+name+' ≠ 0 from by simpa ['+name+',eval] using '+inner+')'
  token('(');op=token()
  if op=='.int':
   unit=number()
   if unit not in [-1,1]:raise ValueError('Unknown denominator unit')
   proof='(one_ne_zero : (1 : K) ≠ 0)' if unit==1 else '(neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))'
   result=proof
  elif op=='.var':
   index=number()
   if not 0<=index<4:raise ValueError('Denominator variable outside retained order')
   result='h.'+['v_ne','N_ne','Y_ne','X_ne'][index]
  elif op=='.mul':result='(mul_ne_zero '+walk()+' '+walk()+')'
  elif op=='.pow':
   base=walk();exponent=number()
   if exponent<0:raise ValueError('Negative polynomial power')
   result=f'(pow_ne_zero {exponent} {base})'
  else:raise ValueError('Unproved denominator primitive '+op)
  token(')');return result
 result=walk()
 if position!=len(tokens):raise ValueError('Trailing denominator circuit tokens')
 return result

def main():
 pins={SRC:'3bc68c589ce36c9d1e9e26a17894436ef7a84833a0ceba903b4a82ea6a5c4d22',
       FLUX:'a34a216b9449668df89ad7ed6236008cb0f983a9b76b1ead97a2231a140391b7',
       REC:'8e2d19463e56c84cb7a4aa00b662050a220f70dfa496216bf86107667f58f8e1'}
 sources={}
 for path,pin in pins.items():
  data=path.read_bytes()
  if hashlib.sha256(data).hexdigest()!=pin:raise ValueError('Immutable original term source changed: '+str(path))
  sources[path]=json.loads(data)
 original,fl,rec=[sources[path] for path in [SRC,FLUX,REC]]
 defs={};aliases={}
 def alias(name,e):defs[name]=e.t;aliases[name]=E(name,e.m,e.d);return aliases[name]
 v,N,Y,X=[E(f'(.var {i})',1,tuple(int(i==j) for j in range(4))) for i in range(4)];one=const(1);zero=const(0)
 S=alias('S',v**2-one);C=alias('C',v**6*N**4-one);R1=alias('R1',v**2*X-one);H1=alias('H1',v**4*N**2*X-one)
 R2=alias('R2',v**2*Y-one);H2=alias('H2',v**4*N**2*Y-one);I2=alias('I2',N**2-Y);YmN=alias('YmN',Y-N**2)
 A1=alias('A1',v**2*N**2-X);A2=alias('A2',v**2*N**2-Y);Q=alias('Q',v**2*N**2-one)
 idx=(-times(N**2,Y**2,S**4),times(R2**2,I2,H2))
 leaf=[(-v*R1,S**2),(Q*A1,times(N**2,X,v,S**2,C)),(zero,one),(A1*H1,times(N**2,X,v,S**2))]
 node1=[(-times(v,R1,(v**2*X*Y-one)),X*S**2),(-times(v**5,Q,A1,A2),S**2*C),(zero,one),(A1*H1,times(N**2,X,v,S**2))]
 node2=[(-times(v,R2,(v**2*Y*X-one)),Y*S**2),(-times(v**5,Q,A2,A1),S**2*C),(zero,one),(A2*H2,times(N**2,Y,v,S**2))]
 matrices={}
 for name,fs in [('leaf',leaf),('node1',node1),('node2',node2)]:
  for i,ff in enumerate(fs):matrices[name,i]=(alias(name+'Num'+str(i),ff[0]),alias(name+'Den'+str(i),ff[1]))
 idx=(alias('indexNum',idx[0]),alias('indexDen',idx[1]))
 supp=fl['incident_flux_records'][0]['supported_original_flux_components'];b=[];c=[]
 bden0=times(I2,R2**2,H2);cden0=times(I2,R2**2,R1**2,H2,H1)
 for i,p in enumerate(supp):
  b.append((alias('bNum'+str(i),raw(p['original_b']['original_fraction']['numerator'])),alias('bDen'+str(i),bden0*(C if i else one))))
  c.append((alias('cNum'+str(i),raw(p['canceled_c']['original_fraction']['numerator'])),alias('cDen'+str(i),cden0*(C if i else one))))
 coef={};locs=[]
 for ri,r in enumerate(fl['incident_flux_records']):
  for p in r['original_coefficient13_nonzero']:
   val=p['value'];col=p['incident_basis_column'];recipe=val['denominator_factor_recipe'];a=bb=mm=0
   for f in recipe['factors']:
    pp=f['polynomial'];mult=f['multiplicity']
    if pp==[[[1,0,0,0,0],'1','1']]:a+=mult
    if pp==[[[0,1,0,0,0],'1','1']]:bb+=mult
    if pp[1:]==[[[3,2,0,0,0],'1','1']] and pp[0][1]=='-1':mm=mult
   dd=times(const(int(recipe['unit_numerator'])),v**a,N**bb,YmN,R2**2,C**mm,H2)
   num=alias('aNum'+str(len(locs)),raw(val['original_fraction']['numerator']));den=alias('aDen'+str(len(locs)),dd)
   coef[ri,col]=(num,den);locs.append((ri,col))
 shapes=[(one,one),(v**4*N**2,H1),(one,one),(X,one),(v**4*N**2,H1),(one,one),(v**4*N**2,H1),(v**2,R1),(one,one),(X,one),(v**4*N**2,H1),(v**2,R1),(v**4,R1**2)]
 phys=[0,0,1,1,1,2,2,2,3,3,3,3,3]
 basis=[]
 for i,f in enumerate(shapes):basis.append((alias('shapeNum'+str(i),f[0]),alias('shapeDen'+str(i),f[1])))
 crows=[[c[0],c[1],(zero,one),(zero,one)],[(zero,one),(zero,one),c[0],(zero,one)]]
 brows=[[b[0],b[1],(zero,one),(zero,one)],[(zero,one),(zero,one),b[0],(zero,one)]]
 m={}
 for r in range(4):
  for cc in range(4):m[r,cc]=prod(matrices['leaf',2*(r//2)+cc//2],matrices['node1',2*(r%2)+cc%2])
 cases=[]
 indexmap={(0,i):i for i in range(4)}|{(1,2):22,(1,3):23}
 for (ri,cc),ind in indexmap.items():
  targets=[prod(idx,matrices['node2',cc%2]) if cc//2==ri else (zero,one)]
  targets +=[prod(crows[ri][j],m[j,cc]) for j in range(4)]
  targets +=[brows[ri][cc]]
  targets +=[negfrac(prod(coef.get((ri,i),(zero,one)),basis[i])) if phys[i]==cc else (zero,one) for i in range(13)]
  for term,(num,den) in enumerate(targets):
   org=original['identities'][ind]['original_rational_terms'][term]
   np,dp=[source_polynomial(org[side],[0,1,3,2]) for side in ['numerator','denominator']]
   nn,dd=[decode(e.t,4,defs) for e in [num,den]]
   assert not add(mul(np,dd),{e:-a for e,a in mul(nn,dp).items()}),(ind,term)
   if np:
    cases.append((ri,cc,ind,term,num,den,np,dp))
   else:assert not nn,(ind,term)
 lines=['import JonesRec.Holonomic.FirstK2CoefficientRecipes811','import JonesRec.Holonomic.FirstK2ScalarGuards811','',
 'namespace JonesRec.Holonomic.FirstK2TermComparisons811','open Recon.PolynomialCircuit JonesRec.Ore.Check.A811FirstK2Scalar',
 'open scoped Matrix BigOperators','noncomputable section','variable {K : Type*} [Field K]',
 'set_option maxHeartbeats 0','set_option maxRecDepth 100000','set_option exponentiation.threshold 100000000',
 'abbrev Regular (v N Y X : K) := FirstK2ScalarGuards811.Regular v N Y X',
 'def originalNumerator (r : Fin 2) (c : Fin 4) : Fin 19 → Expr 4 :=',
 '  (![![FULLINCIDENT_K2_0_C0.originalNumeratorCircuits,FULLINCIDENT_K2_0_C1.originalNumeratorCircuits,',
 '      FULLINCIDENT_K2_0_C2.originalNumeratorCircuits,FULLINCIDENT_K2_0_C3.originalNumeratorCircuits],',
 '    ![(fun _ => .int 0),(fun _ => .int 0),FULLINCIDENT_K2_5_C2.originalNumeratorCircuits,',
 '      FULLINCIDENT_K2_5_C3.originalNumeratorCircuits]] r) c',
 'def originalDenominator (r : Fin 2) (c : Fin 4) : Fin 19 → Expr 4 :=',
 '  (![![FULLINCIDENT_K2_0_C0.originalDenominatorCircuits,FULLINCIDENT_K2_0_C1.originalDenominatorCircuits,',
 '      FULLINCIDENT_K2_0_C2.originalDenominatorCircuits,FULLINCIDENT_K2_0_C3.originalDenominatorCircuits],',
 '    ![(fun _ => .int 1),(fun _ => .int 1),FULLINCIDENT_K2_5_C2.originalDenominatorCircuits,',
 '      FULLINCIDENT_K2_5_C3.originalDenominatorCircuits]] r) c',
 'def originalTerm (v N Y X : K) (r : Fin 2) (c : Fin 4) (i : Fin 19) : K :=',
 '  eval ![v,N,Y,X] (originalNumerator r c i)/eval ![v,N,Y,X] (originalDenominator r c i)',
 'theorem original_scalar_sum (v N Y X : K) (h : Regular v N Y X) (r : Fin 2) (c : Fin 4) :',
 '    ∑ i,originalTerm v N Y X r c i=0 := by','  fin_cases r <;> fin_cases c']
 for ind in [0,1,2,3,None,None,22,23]:
  if ind is None:lines +=['  · simp [originalTerm,originalNumerator,eval]']
  else:
   rr=0 if ind<4 else 5;cc=ind if ind<4 else ind-20
   lines +=[f'  · exact FULLINCIDENT_K2_{rr}_C{cc}.original_rational_algebra _',f'      (FirstK2ScalarGuards811.N{ind}.original_denominators_ne v N Y X h)',f'      (FirstK2ScalarGuards811.N{ind}.original_common_ne v N Y X h)']
 lines +=[f'def {n} : Expr 4 := {t}' for n,t in defs.items()]
 for name in ['S','C','R1','H1','R2','H2','I2','YmN']:
  lines +=[f'theorem guard{name}_ne (v N Y X : K) (h : Regular v N Y X) :',
           f'    eval ![v,N,Y,X] {name} ≠ 0 := by']
  if name=='YmN':
   lines +=['  have hy : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.I2_ne using 1 <;> ring',
            '  simpa [YmN,eval,sub_eq_add_neg] using hy']
  else:lines +=[f'  simpa [{name},eval,sub_eq_add_neg] using h.{name}_ne']
  lines +=[f'#print axioms guard{name}_ne']
 checks=[]
 for ri,cc,ind,term,num,den,np,dp in cases:
  org=original['identities'][ind]['original_rational_terms'][term]
  def stats(p):return sum(abs(int(n)) for e,n,d in p),tuple(max((e[j] for e,n,d in p),default=0) for j in [0,1,3,2])
  nm,nd=stats(org['numerator']);dm,dd=stats(org['denominator']);bound=max(max(nd[j]+den.d[j],num.d[j]+dd[j]) for j in range(4))+1
  height=nm*den.m+num.m*dm;base=1<<max(1,height.bit_length());name=f'R{ri}C{cc}T{term}'
  lines +=['',f'namespace {name}',f'def numerator : Expr 4 := {num.t}',f'def denominator : Expr 4 := {den.t}',
  f'def nx : Expr 4 := originalNumerator {ri} {cc} {term}',f'def dx : Expr 4 := originalDenominator {ri} {cc} {term}',
  'def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))',
  'theorem cross_binding (v N Y X : K) :',
  '    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=',
  '      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by',
  '  apply sub_eq_zero.mp',f'  have hc := check_sound crossCircuit {bound} {base} [{base}] 0 (by decide) ![v,N,Y,X]',
  '  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc',
  'theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :',
  '    eval ![v,N,Y,X] denominator ≠ 0 := by',
  '  simpa [denominator,eval] using '+nonzero_proof(den.t,defs),
  'theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :',
  f'    originalTerm v N Y X {ri} {cc} {term}=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by',
  '  apply (div_eq_div_iff',f'    (FirstK2ScalarGuards811.N{ind}.original_denominators_ne v N Y X h {term})',
  '    (denominator_ne v N Y X h)).2','  exact cross_binding v N Y X',
  '#print axioms cross_binding','#print axioms denominator_ne','#print axioms fraction_binding',f'end {name}']
  checks.append({'source_index':ind,'term_index':term,'degree_bound':bound,'base':base,'row':ri,'physical_column':cc})
 lines +=['#print axioms original_scalar_sum','end','end JonesRec.Holonomic.FirstK2TermComparisons811']
 OUT.write_text('\n'.join(lines)+'\n')
 out={'schema':'first_k2_original_term_comparisons_v1','source_sha256':pins[SRC],'flux_source_sha256':pins[FLUX],'source_recipe_sha256':pins[REC],'coefficient_locations':locs,'term_cross_checks':checks,'nonzero_term_count':len(cases),'all_exact_preflight':True,'lean_sha256':hashlib.sha256(OUT.read_bytes()).hexdigest(),'terminating_compositional_guard_proofs':True,'kernel_checked':False,'ann_all_proved':False}
 (ROOT/'out/holonomic_source/parallel_811/first_k2_term_comparison_preflight.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({'module':str(OUT),'nonzero_terms':len(cases),'all_exact_preflight':True}))
if __name__=='__main__':main()
