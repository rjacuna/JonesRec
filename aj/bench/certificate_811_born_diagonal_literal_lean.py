"""Render bounded literal D11 contraction comparisons; run Sage via memory_guard."""
import argparse,hashlib,json
from pathlib import Path
from sage.all import QQ,PolynomialRing
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
PINS={'actual_physical_e0_pullback_char0_recipe.json':'2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff','actual_integrated_terminal_two_first_cleared_recipe_char0.json':'0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4','actual_born_diagonal_contraction_modulo_upper2.json':'f59791efd7465f362e60924c373cbba0335289e15e0989dfeec4a1b8c00c6c7c'}
D={}
for name,pin in PINS.items():
 b=(OUT/name).read_bytes()
 if hashlib.sha256(b).hexdigest()!=pin:raise ValueError(name)
 D[name]=json.loads(b)
P=PolynomialRing(QQ,['v','N']);v,N=P.gens()
def pol(rows,role):
 r=P(0)
 for e,a,b in rows:
  if int(b)!=1:raise ValueError('nonintegral original')
  if role=='constraint' and any(e[2:]):raise ValueError('G depends on X1')
  n=e[1]+(2*e[2] if role=='diagonal' else 0)
  r+=QQ(a)*v**e[0]*N**n
 return r
def expr(p):
 terms=[]
 for (a,b),c in sorted(p.dict().items()):
  if c.denominator()!=1:raise ValueError('rational core')
  factors=[f'({int(c)} : K)']
  if a:factors.append(f'v^{a}')
  if b:factors.append(f'N^{b}')
  terms.append('*'.join(factors))
 return ' + '.join(terms) or '0'
def rawexpr(rows):
 terms=[]
 for e,a,b in rows:
  if len(e)!=3 or int(b)!=1:raise ValueError('original D variable/unit changed')
  terms.append('*'.join([f'({a} : K)']+[f'{x}^{n}' for x,n in zip(['v','N','Y'],e) if n]))
 return ' + '.join(terms) or '0'
def factor_expr(p):return str(p.factor())
NS='JonesRec.Holonomic.BornDiagonalLiteral811'
header=f'''import JonesRec.Holonomic.BornDiagonalCompact811
import JonesRec.Holonomic.TerminalOriginalScalar811.Point

namespace {NS}
open TerminalFirstRecipes811 TerminalFirstGuards811 SecondSourceTerminalSource811 BornDiagonalCompact811
open Recon.PolynomialCircuit
open scoped Matrix BigOperators
noncomputable section
variable {{K : Type*}} [Field K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
'''
s=header
raw=D['actual_physical_e0_pullback_char0_recipe.json']['original_bare_born_D11_row0_pairs']
for item in raw:
 i=item['column']
 # The full pinned raw literals are specialized at exactly Y=N², with signs.
 for tag in ['numerator','denominator']:
  p=pol(item[tag],'diagonal');s+=f'\ndef raw{tag}{i} (v N Y : K) : K := {rawexpr(item[tag])}\n\ndef {tag}{i} (v N : K) : K := raw{tag}{i} v N (N^2)\n'
  if tag=='denominator':s+=f'\ntheorem denominator{i}_factor (v N : K) : denominator{i} v N = {factor_expr(p)} := by\n  unfold denominator{i} rawdenominator{i}\n  ring\n'
 s+=f'\ndef value{i} (v N : K) : K := numerator{i} v N / denominator{i} v N\n'
s+='\ndef originalRow (v N : K) : Fin 11 → K := !['+','.join(f'value{i} v N' for i in range(11))+']\n'
old=D['actual_integrated_terminal_two_first_cleared_recipe_char0.json']
for i in range(66,71):
 for tag in ['numerator','denominator']:
  p=pol(old['literal_fraction_catalog'][i][tag],'constraint');s+=f'\ndef g{tag}{i} (v N : K) : K := {expr(p)}\n'
  if tag=='denominator':s+=f'\ntheorem gdenominator{i}_factor (v N : K) : gdenominator{i} v N = {factor_expr(p)} := by\n  unfold gdenominator{i}\n  ring\n'
 s+=f'\ndef gvalue{i} (v N : K) : K := gnumerator{i} v N / gdenominator{i} v N\n'
 s+=f'''\ntheorem gvalue{i}_binding (v N : K) : gvalue{i} v N = originalValue v N 1 {i} := by
  change gnumerator{i} v N / gdenominator{i} v N =
    eval ![v,N,1] originalNumerator{i} / eval ![v,N,1] originalDenominator{i}
  congr 1 <;>
    norm_num [gnumerator{i},gdenominator{i},
      originalNumerator{i},originalDenominator{i},Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons,eval] <;> ring
'''
report=D['actual_born_diagonal_contraction_modulo_upper2.json']
for i,o in enumerate(report['multipliers2']):
 for tag in ['numerator','denominator']:
  p=pol(o[tag],'encoded');s+=f'\ndef m{tag}{i} (v N : K) : K := {expr(p)}\n'
  if tag=='denominator':s+=f'\ntheorem mdenominator{i}_factor (v N : K) : mdenominator{i} v N = {factor_expr(p)} := by\n  unfold mdenominator{i}\n  ring\n'
 s+=f'\ndef multiplier{i} (v N : K) : K := mnumerator{i} v N / mdenominator{i} v N\n'
s+='''
def multipliers (v N : K) : Fin 2 → K := ![multiplier0 v N,multiplier1 v N]
def prefixRational (v N : K) : Fin 8 → K := ![
 -(v^6*N^4-1)/(v^5*N^4*(v^2-1)),(v^6*N^4-1)/(v^9*N^6),0,
 -(v^6*N^4-1)/(v^5*N^4*(v^2-1)),(v^6*N^4-1)/(v^9*N^6),0,0,
 v^2*N^2*(v^2-1)/(v^6*N^4-1)]
def compactG (v N : K) : Matrix (Fin 2) (Fin 8) K := ![
 ![1,gvalue66 v N,0,0,gvalue66 v N,gvalue67 v N,0,gvalue68 v N],
 ![0,0,0,1,0,gvalue69 v N,0,gvalue70 v N]]
'''
s+='\nend\nend '+NS+'\n';files={'Data.lean':s}
guard_expr={3:'1-v^2+v^4*N^2',5:'v^3*N^2-1',6:'v^3*N^2+1',7:'1-N^2-v^2*N^2+v^4*N^4',10:'v*N-1',11:'v*N+1',12:'v^2*N-1',13:'v^2*N+1',15:'N',16:'v',17:'v-1',18:'v+1'}
# Exact raw-denominator LCM leaves, avoiding duplicated denominator expansion.
K=P.fraction_field()
B=v**2-1;T=v**4*N**2-1;C=v**6*N**4-1
geoms={'mixedClosedFactor v':(-v**2,B),
 'mixedPoleFactor v N':(P(1),v**2*N**2),
 'mixedTopFactor v N':(v**4*N**2,C),
 'selfClosedFactor v N':(-C,N**2*B*T),
 'selfPoleFactor v N':(C*(1-N**2),v**2*N**4*B*T),
 'selfTopFactor v N':(v**2,T)}
cols=[[(0,None),(3,'mixedClosedFactor v')],[(1,None),(3,'mixedPoleFactor v N')],
 [(2,None),(3,'mixedTopFactor v N')],[(4,None),(8,'mixedClosedFactor v'),(9,'selfClosedFactor v N')],
 [(5,None),(8,'mixedPoleFactor v N')],[(6,None),(9,'selfPoleFactor v N')],
 [(7,None),(8,'mixedTopFactor v N'),(9,'selfTopFactor v N')],[(10,None)]]
gamma_pair=(-B*(v**10*N**4-1)**2*(v**2*N**2+1)*(v**4*N**2+1),v**17*N**8*T**2*C)
prefixes={0:(-C,v**5*N**4*B,'-(v^6*N^4-1)/(v^5*N^4*(v^2-1))'),
 1:(C,v**9*N**6,'(v^6*N^4-1)/(v^9*N^6)'),
 7:(v**2*N**2*B,C,'v^2*N^2*(v^2-1)/(v^6*N^4-1)')}
prefixes[3]=prefixes[0];prefixes[4]=prefixes[1]
Gids=[[None,66,0,0,66,67,0,68],[0,0,0,None,0,69,0,70]]
for a in range(8):
 terms=[]
 for i,g in cols[a]:
  num=pol(raw[i]['numerator'],'diagonal');den=pol(raw[i]['denominator'],'diagonal')
  e=f'value{i} v N';defs=[f'value{i}',f'numerator{i}',f'rawnumerator{i}',f'denominator{i}',f'rawdenominator{i}']
  if g:
   gn,gd=geoms[g];num*=gn;den*=gd;e=f'({e}) * ({g})';defs.append(g.split()[0])
  terms.append((e,num,den,defs,'lhs'))
 if a in prefixes:
  pn,pd,pe=prefixes[a];gn,gd=gamma_pair
  terms.append((f'gamma v N * ({pe})',gn*pn,gd*pd,['gamma'],'rhs'))
 for r in range(2):
  gid=Gids[r][a]
  if gid==0:continue
  num=pol(report['multipliers2'][r]['numerator'],'encoded');den=pol(report['multipliers2'][r]['denominator'],'encoded')
  e=f'multiplier{r} v N';defs=[f'multiplier{r}',f'mnumerator{r}',f'mdenominator{r}']
  if gid:
   num*=pol(old['literal_fraction_catalog'][gid]['numerator'],'constraint')
   den*=pol(old['literal_fraction_catalog'][gid]['denominator'],'constraint')
   e=f'({e}) * (gvalue{gid} v N)';defs += [f'gvalue{gid}',f'gnumerator{gid}',f'gdenominator{gid}']
  terms.append((e,num,den,defs,'rhs'))
 common=P(1)
 for _,_,den,_,_ in terms:common=common.lcm(den)
 common=common/common.content();common=P(common)
 cleared=[]
 for _,num,den,_,_ in terms:
  q,rem=common.quo_rem(den)
  assert not rem
  cleared.append((q,num*q))
 assert sum(cp if t[4]=='lhs' else -cp for t,(_,cp) in zip(terms,cleared))==0
 s=f'import {NS}.Data\nimport JonesRec.Holonomic.FirstFluxCommonDenominator\n\nnamespace {NS}.C{a}\nopen {NS} TerminalFirstRecipes811 TerminalFirstGuards811 SecondSourceTerminalSource811 BornDiagonalCompact811\nopen scoped Matrix BigOperators\nnoncomputable section\nvariable {{K : Type*}} [Field K]\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 100000\n'
 s+=f'def common (v N : K) : K := {factor_expr(common)}\n'
 for j,(_,cp) in enumerate(cleared):s+=f'def cleared{j} (v N : K) : K := {expr(cp)}\n'
 s+='theorem cleared_identity (v N : K) : '+ ' + '.join(f'cleared{j} v N' for j,t in enumerate(terms) if t[4]=='lhs')+' = '+ (' + '.join(f'cleared{j} v N' for j,t in enumerate(terms) if t[4]=='rhs') or '0')+' := by\n  unfold '+ ' '.join(f'cleared{j}' for j in range(len(terms)))+'\n  ring\n'
 s+=f'theorem coefficient (v N : K) (h : Regular v N 1) :\n    (∑ i : Fin 11, originalRow v N i * terminalIncidentMatrix v N i {a}) =\n      gamma v N * prefixRational v N {a} + multiplier0 v N * compactG v N 0 {a} +\n        multiplier1 v N * compactG v N 1 {a} := by\n'
 for i in [3,5,6,7,10,11,12,13,15,16,17,18]:s+=f'  have hf{i} := h.nonzero {i} (by decide)\n  rw [factor_binding] at hf{i}\n  change {guard_expr[i]} ≠ 0 at hf{i}\n'
 if a==7:
  s+='  have hf2 := h.nonzero 2 (by decide)\n  rw [factor_binding] at hf2\n  change v^2*N^2+1 ≠ 0 at hf2\n'
 s+='  have hB := TerminalOriginalScalar811.Point.S_ne v N h\n  have hT := TerminalOriginalScalar811.Point.T_ne v N h\n  have hC := TerminalOriginalScalar811.Point.C_ne v N h\n'
 s+='  have hc3 : v^4*N^2-v^2+1 ≠ 0 := by\n    have he : v^4*N^2-v^2+1 = 1-v^2+v^4*N^2 := by ring\n    rw [he]; exact hf3\n  have hc7 : v^4*N^4-v^2*N^2-N^2+1 ≠ 0 := by\n    have he : v^4*N^4-v^2*N^2-N^2+1 = 1-N^2-v^2*N^2+v^4*N^4 := by ring\n    rw [he]; exact hf7\n'
 guards='hB,hT,hC,'+', '.join('hf'+str(i) for i in [3,5,6,7,10,11,12,13,15,16,17,18])
 s+=f'  have hD : common v N ≠ 0 := by\n    unfold common\n    exact by simpa only [mul_ne_zero_iff,pow_ne_zero_iff] using (by simp only [mul_ne_zero_iff]; repeat\' constructor <;> first | assumption | exact pow_ne_zero _ hB | exact pow_ne_zero _ hT | exact pow_ne_zero _ hC | exact pow_ne_zero _ hf3 | exact pow_ne_zero _ hf5 | exact pow_ne_zero _ hf6 | exact pow_ne_zero _ hf7 | exact pow_ne_zero _ hf10 | exact pow_ne_zero _ hf11 | exact pow_ne_zero _ hf12 | exact pow_ne_zero _ hf13 | exact pow_ne_zero _ hf15 | exact pow_ne_zero _ hf16 | exact pow_ne_zero _ hf17 | exact pow_ne_zero _ hf18 | norm_num : {factor_expr(common)} ≠ 0)\n'
 for j,((e,num,den,defs,_),(q,cp)) in enumerate(zip(terms,cleared)):
  s+=f'  have hb{j} : ({expr(den)}) ≠ (0 : K) := by\n    have hd : ({expr(den)} : K) = {factor_expr(den)} := by ring\n    rw [hd]\n    exact by simp only [mul_ne_zero_iff]; repeat\' constructor <;> first | assumption | exact pow_ne_zero _ hB | exact pow_ne_zero _ hT | exact pow_ne_zero _ hC | exact pow_ne_zero _ hf3 | exact pow_ne_zero _ hf5 | exact pow_ne_zero _ hf6 | exact pow_ne_zero _ hf7 | exact pow_ne_zero _ hf10 | exact pow_ne_zero _ hf11 | exact pow_ne_zero _ hf12 | exact pow_ne_zero _ hf13 | exact pow_ne_zero _ hf15 | exact pow_ne_zero _ hf16 | exact pow_ne_zero _ hf17 | exact pow_ne_zero _ hf18 | norm_num\n'
  s+=f'  have ht{j} : {e} = cleared{j} v N / common v N := by\n    calc\n      {e} = ({expr(num)}) / ({expr(den)}) := by\n        simp only [{",".join(defs)},div_mul_div_comm] <;> (congr 1 <;> ring)\n      _ = (({expr(num)}) * ({expr(q)})) / common v N :=\n        FirstFluxCommonDenominator.fraction _ _ _ _ hb{j} hD (by unfold common; ring)\n      _ = cleared{j} v N / common v N := by congr 1; unfold cleared{j}; ring\n'
 lhs=[]
 for i in range(11):
  g=next((g for j,g in cols[a] if i==j),'ZERO')
  lhs.append(f'value{i} v N * '+('0' if g=='ZERO' else ('1' if g is None else f'({g})')))
 pe=prefixes[a][2] if a in prefixes else '0'
 gs=['0' if Gids[r][a]==0 else ('1' if Gids[r][a] is None else f'gvalue{Gids[r][a]} v N') for r in range(2)]
 s+='  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]\n'
 s+='  change '+ ' + ('.join(lhs)+' + 0'+')'*10+f' = gamma v N * ({pe}) + multiplier0 v N * ({gs[0]}) + multiplier1 v N * ({gs[1]})\n'
 s+='  simp only [mul_zero,zero_mul,add_zero,zero_add,mul_one,one_mul]\n'

 s+='  rw ['+', '.join(f'ht{j}' for j in range(len(terms)))+']\n'
 s+='  simp only [← add_div]\n  convert congrArg (fun x : K => x / common v N) (cleared_identity v N) using 1 <;> ring\n#print axioms coefficient\nend\nend '+NS+f'.C{a}\n'
 files[f'C{a}.lean']=s
 print('LCM',a,'degree',common.total_degree(),'termcounts',[len(cp.dict()) for _,cp in cleared],flush=True)
main='import JonesRec.Holonomic.BornDiagonalAssembly811\n'+''.join(f'import {NS}.C{i}\n' for i in range(8))
main+=f'\nnamespace {NS}\nopen TerminalFirstRecipes811 TerminalFirstGuards811 SecondSourceTerminalSource811 BornDiagonalCompact811\nopen scoped Matrix BigOperators\nnoncomputable section\nvariable {{K : Type*}} [Field K]\n'
main+='\ntheorem compactG_binding (v N : K) : compactG v N = scalarConstraint2x8 v N := by\n  funext r a\n  fin_cases r <;> fin_cases a <;>\n    simp [compactG,scalarConstraint2x8,scalarConstraint2x8Ids,\n      scalarConstraint2x8Ids0,scalarConstraint2x8Ids1,valueOpt,\n      Matrix.cons_val,gvalue66_binding,gvalue67_binding,gvalue68_binding,\n      gvalue69_binding,gvalue70_binding,TerminalFirstRecovery811.unit_value]\n\ntheorem prefixRational_at (v : K) [Ore.QGeneric v] (n : ℕ) :\n    prefixRational v (v^n) = PhysicalSecondCreatedPrefix811.prefixRow v n := by\n  funext a\n  fin_cases a <;>\n    simp [prefixRational,PhysicalSecondCreatedPrefix811.prefixRow,\n      PhysicalSecondCreatedPrefix811.constantCoefficient,\n      PhysicalSecondCreatedPrefix811.mixedCoefficient,\n      div_eq_mul_inv,BornColorCompact811.reciprocal_top]\n\ntheorem coefficient_identity (v N : K) (h : Regular v N 1) (a : Fin 8) :\n    (∑ i : Fin 11, originalRow v N i * terminalIncidentMatrix v N i a) =\n      gamma v N * prefixRational v N a + multipliers v N 0 * scalarConstraint2x8 v N 0 a +\n        multipliers v N 1 * scalarConstraint2x8 v N 1 a := by\n  rw [← compactG_binding]\n  simp only [multipliers,Matrix.cons_val_zero,Matrix.cons_val_one]\n  fin_cases a\n'
for i in range(8):main+=f'  · exact C{i}.coefficient v N h\n'
main+='\ntheorem actual_coefficient_identity (v : K) [Ore.QGeneric v] [Algebra ℚ K]\n    (hv : Transcendental ℚ v) (n : ℕ) (a : Fin 8) :\n    (∑ i : Fin 11, originalRow v (v^n) i * terminalIncidentMatrix v (v^n) i a) =\n      gamma v (v^n) * PhysicalSecondCreatedPrefix811.prefixRow v n a +\n        multipliers v (v^n) 0 * scalarConstraint2x8 v (v^n) 0 a +\n        multipliers v (v^n) 1 * scalarConstraint2x8 v (v^n) 1 a := by\n  rw [← prefixRational_at v n]\n  exact coefficient_identity v (v^n) (first_lower_guard v hv n) a\n\n#print axioms compactG_binding\n#print axioms prefixRational_at\n#print axioms coefficient_identity\n#print axioms actual_coefficient_identity\nend\n'
main+= '''
noncomputable section
variable {K : Type*} [Field K]
theorem actual_source_row (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) :
    ThirdEndpointSource811.born3Source v (n+1) (n+1) 0 =
      dotProduct (originalRow v (v^n)) (ThirdEndpointSource811.born3Source v n n) := by
  apply BornDiagonalAssembly811.actual_source_row v hv n
    (originalRow v (v^n)) (multipliers v (v^n))
  exact actual_coefficient_identity v hv n

theorem actual_formal_source_row (n : ℕ) :
    ThirdEndpointSource811.born3Source TerminalFirstFormalSource811.v (n+1) (n+1) 0 =
      dotProduct (originalRow TerminalFirstFormalSource811.v (TerminalFirstFormalSource811.v^n))
        (ThirdEndpointSource811.born3Source TerminalFirstFormalSource811.v n n) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  exact actual_source_row TerminalFirstFormalSource811.v
    TerminalFirstFormalSource811.parameter_transcendental n
#print axioms actual_source_row
#print axioms actual_formal_source_row
end
'''
main+='end '+NS+'\n'
files['Main.lean']=main
folder=ROOT/'lean/JonesRec/Holonomic/BornDiagonalLiteral811';folder.mkdir(exist_ok=True)
a=argparse.ArgumentParser();a.add_argument('--check',action='store_true');args=a.parse_args()
for name,s in files.items():
 p=(folder.parent/'BornDiagonalLiteral811.lean') if name=='Main.lean' else folder/name
 if args.check:
  if p.read_text()!=s:raise ValueError('generated file differs '+name)
 elif not p.exists() or p.read_text()!=s:p.write_text(s)
print('generated bounded diagonal modules',len(files),flush=True)
