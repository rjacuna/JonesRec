"""Original term5 upper cancellations with independent actual upper domains."""
from pathlib import Path
import re
R=Path(__file__).resolve().parents[2]
L=['import JonesRec.Skein.K811Color2FirstAxisFactorAway811']
for c in [1,2,3]:L.append(f'import JonesRec.Skein.K811Color2FirstAxisC{c}OriginalGuards811');L.append(f'import JonesRec.Skein.K811Color2FirstAxisC{c}DenominatorGuards811')
L+=['namespace JonesRec.Skein.K811Color2FirstAxisUpper811','open Recon.PolynomialCircuit K811Color2FirstAxisFactorAway811','noncomputable section','variable {K : Type*} [Field K]','set_option maxHeartbeats 2000000','set_option maxRecDepth 100000']
for c in [1,2,3]:
 mod='JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C'+str(c)+('Split.Data'if c==3 else'');ns=mod.removeprefix('JonesRec.Skein.').removesuffix('.Data');s=(R/('lean/'+mod.replace('.','/')+'.lean')).read_text();defs=dict(re.findall(r'^def (\w+) : Expr 4 := (.*)$',s,re.M));ref=re.search(r'^def originalNumeratorCircuits : Fin 19 → Expr 4 := !\[(.*)\]$',s,re.M)[1].split(', ')[5]
 def dep(n,seen=None):
  seen=set()if seen is None else seen
  if n in seen:return seen
  seen.add(n)
  for child in re.findall(r'\bp\d+(?:_chunk\d+)?\b',defs[n]):dep(child,seen)
  return seen
 ds=','.join(ns+'.'+n for n in sorted(dep(ref)))
 count=int(re.search(r'^def originalSourceFactorGuards : Fin (\d+)',s,re.M)[1])
 L +=[f'theorem numerator{c}_upper_zero (v N Y : K) :',f'    eval ![v,N,v^2*N^2,Y] ({ns}.originalNumeratorCircuits 5)=0 := by',f'  change eval ![v,N,v^2*N^2,Y] {ns}.{ref}=0',f'  simp [{ds},eval]','  all_goals ring',f'theorem actual_upper_denominator{c}_nonzero (v : K) [Ore.QGeneric v] (n k2 : ℕ)',f'    (h2 : k2≤n) :',f'    eval ![v,v^n,(v^(n+1))^2,(v^k2)^2] ({ns}.originalDenominatorCircuits 5)≠0 :=',f'  K811Color2FirstAxisC{c}DenominatorGuards811.original_nonzero _ _ _ _',f'    (actual_factor_nonzero_away v n (n+1) k2 (by omega) h2) 5',f'theorem actual_upper_preproduct{c}_nonzero (v : K) [Ore.QGeneric v] (n k2 : ℕ)',f'    (h2 : k2≤n) (r : Fin '+str(count)+') :',f'    eval ![v,v^n,(v^(n+1))^2,(v^k2)^2] ({ns}.originalSourceFactorGuards r)≠0 :=',f'  K811Color2FirstAxisC{c}OriginalGuards811.original_nonzero _ _ _ _',f'    (actual_factor_nonzero_away v n (n+1) k2 (by omega) h2) r']

L +=[f'#print axioms {name}{c}{suffix}'for c in [1,2,3]for name,suffix in [('numerator','_upper_zero'),('actual_upper_denominator','_nonzero'),('actual_upper_preproduct','_nonzero')]]+['end','end JonesRec.Skein.K811Color2FirstAxisUpper811'];p=R/'lean/JonesRec/Skein/K811Color2FirstAxisUpper811.lean';t='\n'.join(L)+'\n'
if p.exists():assert p.read_text()==t
else:p.write_text(t)
