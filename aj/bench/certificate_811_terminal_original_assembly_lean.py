#!/usr/bin/env python3
"""Render finite original Et layouts and their tensor geometry assembly."""
import hashlib
import json
from pathlib import Path
from certificate_811_terminal_original_scalar_lean import ROOT,load
from certificate_811_terminal_original_tensor_lean import FULL,PIN

ns='JonesRec.Holonomic.TerminalOriginalScalar811';d=load('actual_terminal_original_canonical_recovery_scalar_recipe.json');table=[[None]*6 for _ in range(11)]
for e in d['scalar11x6_entries']:table[e['row']][e['column']]=e['fraction_id']
m={'target_table':table}
lines=[*[f'import {ns}.F{i}' for i in range(18)],f'import {ns}.Point','',f'namespace {ns}','open Data','open TerminalFirstRecipes811','open scoped Matrix BigOperators','noncomputable section','variable {K : Type*} [Field K]','set_option maxHeartbeats 3000000','set_option maxRecDepth 100000','set_option linter.unusedSimpArgs false','theorem original_scalar_binding (v N : K) (h : Regular v N 1) :','    targetMatrix v N=pointMatrix v N*TerminalFirstRecovery811.recoveryMatrix8x6 v N := by','  funext r c','  fin_cases r']
for r in range(11):
 lines+=['  · fin_cases c']
 for c,sid in enumerate(m['target_table'][r]):
  defs=f'targetMatrix,targetIds,targetIds{r},targetOpt,targetValue,pointMatrix,pointIds,pointIds{r},pointOpt,pointValue,Matrix.mul_apply,Fin.sum_univ_succ,TerminalFirstRecovery811.recoveryMatrix8x6,TerminalFirstRecovery811.unit_value'
  if sid is None:lines += [f'    · simp [{defs}]']
  else:lines += [f'    · simpa [{defs}] using (F{sid}.fraction_binding v N h).symm']
lines += ['theorem canonical_scalar_binding (v N : K) (h : Regular v N 1) :','    targetMatrix v N=SecondSourceTerminalSource811.terminalIncidentMatrix v N*','      TerminalFirstRecovery811.recoveryMatrix8x6 v N := by','  rw [original_scalar_binding v N h,Point.matrix_binding v N h]','#print axioms original_scalar_binding','#print axioms canonical_scalar_binding','end',f'end {ns}']
(ROOT/'lean/JonesRec/Holonomic/TerminalOriginalScalar811.lean').write_text('\n'.join(lines)+'\n')

ns='JonesRec.Holonomic.TerminalOriginalTensor811'
scalar='JonesRec.Holonomic.TerminalOriginalScalar811'
raw=FULL.read_bytes();assert hashlib.sha256(raw).hexdigest()==PIN
f=json.loads(raw);pointers=[[None]*12 for _ in range(44)]
for e in f['original_Et44x12_sparse']:pointers[e['row']][e['column']]=e['original_fraction_id']
m={'pointers':pointers};sm={'target_table':table}
lines=[*[f'import {ns}.F{i}' for i in range(52)],f'import {scalar}','','namespace '+ns,'open Data TerminalOriginalScalar811.Data','open TerminalFirstRecipes811 (Regular)','open SecondSourceTerminalSource811','open scoped Matrix BigOperators','noncomputable section','variable {K : Type*} [Field K]','set_option maxHeartbeats 3000000','set_option maxRecDepth 100000','def scalarTensor (v N Z : K) : Matrix (Fin 44) (Fin 12) K := fun r c =>','  let it : Fin 11 × Fin 4 := finProdFinEquiv.symm r','  let jd : Fin 6 × Fin 2 := finProdFinEquiv.symm c','  targetMatrix v N it.1 jd.1*tailFactor v N Z it.2*','    (if (Boundary13State811.tailBits it.2).2=jd.2 then 1 else 0)','theorem original_tensor_binding (v N Y Z : K) (h : Regular v N 1)','    (hA : lowerPole v N Z≠0) : originalMatrix v N Y Z=scalarTensor v N Z := by','  funext r c','  fin_cases r']
for r in range(44):
 lines += ['  · fin_cases c']
 for c in range(12):
  fid=m['pointers'][r][c];sid=sm['target_table'][r//4][c//2]
  lhs='(0 : K)' if fid is None else f'originalValue{fid} v N Y Z'
  sval='(0 : K)' if sid is None else f'targetValue{sid} v N'
  tail='SecondSourceTerminalPoint811.positiveRatio v N Z' if r%4>=2 else '(1 : K)'
  indicator=1 if r%2==c%2 else 0
  lines += [f'    · change {lhs}={sval}*{tail}*({indicator} : K)']
  if fid is None:lines += ['      simp only [zero_mul,mul_zero]']
  else:lines += [f'      simpa only [mul_one] using F{fid}.fraction_binding v N Y Z h hA']
lines += ['theorem tensor_geometry (v N Z : K) (h : Regular v N 1) :','    scalarTensor v N Z=serializedTerminalMatrix v N Z*','      TerminalFirstRecovery811.recoveryMatrix16x12 v N := by','  funext r c','  let it : Fin 11 × Fin 4 := finProdFinEquiv.symm r','  let jd : Fin 6 × Fin 2 := finProdFinEquiv.symm c','  change targetMatrix v N it.1 jd.1*tailFactor v N Z it.2*','    (if (Boundary13State811.tailBits it.2).2=jd.2 then 1 else 0)=','      ∑ a : Fin 16, serializedTerminalMatrix v N Z r a*','        TerminalFirstRecovery811.recoveryMatrix16x12 v N a c','  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16)]','  simp only [serializedTerminalMatrix,terminalMatrix,TerminalFirstRecovery811.recoveryMatrix16x12,','    Equiv.symm_apply_apply,Fintype.sum_prod_type]','  simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul]','  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]','  change targetMatrix v N it.1 jd.1*tailFactor v N Z it.2*','    (if (Boundary13State811.tailBits it.2).2=jd.2 then 1 else 0)=','      ∑ a : Fin 8, terminalIncidentMatrix v N it.1 a*tailFactor v N Z it.2*','        (if (Boundary13State811.tailBits it.2).2=jd.2 then 1 else 0)*','        TerminalFirstRecovery811.recoveryMatrix8x6 v N a jd.1','  rw [TerminalOriginalScalar811.canonical_scalar_binding v N h]','  change (∑ a : Fin 8, terminalIncidentMatrix v N it.1 a*','        TerminalFirstRecovery811.recoveryMatrix8x6 v N a jd.1)*tailFactor v N Z it.2*','      (if (Boundary13State811.tailBits it.2).2=jd.2 then 1 else 0)= _','  rw [Finset.sum_mul,Finset.sum_mul]','  apply Finset.sum_congr rfl','  intro a ha','  ring','theorem original_canonical_binding (v N Y Z : K) (h : Regular v N 1)','    (hA : lowerPole v N Z≠0) :','    originalMatrix v N Y Z=serializedTerminalMatrix v N Z*','      TerminalFirstRecovery811.recoveryMatrix16x12 v N := by','  rw [original_tensor_binding v N Y Z h hA,tensor_geometry v N Z h]','#print axioms original_tensor_binding','#print axioms tensor_geometry','#print axioms original_canonical_binding','end','end '+ns]
(ROOT/'lean/JonesRec/Holonomic/TerminalOriginalTensor811.lean').write_text('\n'.join(lines)+'\n')


p=ROOT/'lean/JonesRec/Holonomic/TerminalOriginalTensor811.lean'
s=p.read_text();a=s.index('def scalarTensor');b=s.index('theorem original_tensor_binding');c=s.index('theorem tensor_geometry');d=s.index('theorem original_canonical_binding')
s=s[:a]+s[b:c]+s[d:]
s='import JonesRec.Holonomic.TerminalOriginalTensor811.Geometry\n'+s
s=s.replace('open Data TerminalOriginalScalar811.Data','open Data TerminalOriginalScalar811.Data Geometry\nexport Geometry (scalarTensor tensor_geometry)')
p.write_text(s)

(ROOT/'lean/JonesRec/Holonomic/TerminalOriginalTensor811/Geometry.lean').write_text("import JonesRec.Holonomic.TerminalOriginalTensor811.Data\nimport JonesRec.Holonomic.TerminalOriginalScalar811\n\nnamespace JonesRec.Holonomic.TerminalOriginalTensor811.Geometry\nopen Data TerminalOriginalScalar811.Data\nopen TerminalFirstRecipes811 (Regular)\nopen SecondSourceTerminalSource811\nopen scoped Matrix BigOperators\nnoncomputable section\nvariable {K : Type*} [Field K]\nset_option maxHeartbeats 3000000\nset_option maxRecDepth 100000\ndef scalarTensor (v N Z : K) : Matrix (Fin 44) (Fin 12) K := fun r c =>\n  let it : Fin 11 × Fin 4 := finProdFinEquiv.symm r\n  let jd : Fin 6 × Fin 2 := finProdFinEquiv.symm c\n  targetMatrix v N it.1 jd.1*tailFactor v N Z it.2*\n    (if (Boundary13State811.tailBits it.2).2=jd.2 then 1 else 0)\ntheorem tensor_geometry (v N Z : K) (h : Regular v N 1) :\n    scalarTensor v N Z=serializedTerminalMatrix v N Z*\n      TerminalFirstRecovery811.recoveryMatrix16x12 v N := by\n  funext r c\n  let it : Fin 11 × Fin 4 := finProdFinEquiv.symm r\n  let jd : Fin 6 × Fin 2 := finProdFinEquiv.symm c\n  change targetMatrix v N it.1 jd.1*tailFactor v N Z it.2*\n    (if (Boundary13State811.tailBits it.2).2=jd.2 then 1 else 0)=\n      ∑ a : Fin 16, serializedTerminalMatrix v N Z r a*\n        TerminalFirstRecovery811.recoveryMatrix16x12 v N a c\n  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16)]\n  simp only [serializedTerminalMatrix,terminalMatrix,TerminalFirstRecovery811.recoveryMatrix16x12,\n    Equiv.symm_apply_apply,Fintype.sum_prod_type]\n  simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul]\n  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]\n  change (if (Boundary13State811.tailBits it.2).2=jd.2 then\n      targetMatrix v N it.1 jd.1*tailFactor v N Z it.2 else (0 : K))=\n    ∑ a : Fin 8, if (Boundary13State811.tailBits it.2).2=jd.2 then\n      terminalIncidentMatrix v N it.1 a*tailFactor v N Z it.2*\n        TerminalFirstRecovery811.recoveryMatrix8x6 v N a jd.1 else 0\n  by_cases hb : (Boundary13State811.tailBits it.2).2=jd.2\n  · simp only [hb,if_true]\n    rw [TerminalOriginalScalar811.canonical_scalar_binding v N h]\n    change (∑ a : Fin 8, terminalIncidentMatrix v N it.1 a*\n        TerminalFirstRecovery811.recoveryMatrix8x6 v N a jd.1)*tailFactor v N Z it.2= _\n    rw [Finset.sum_mul]\n    apply Finset.sum_congr rfl\n    intro a ha\n    ring\n  · simp only [hb,if_false,Finset.sum_const_zero]\n#print axioms tensor_geometry\nend\nend JonesRec.Holonomic.TerminalOriginalTensor811.Geometry\n")

print(json.dumps(dict(original_scalar_positions=66,original_tensor_positions=528,ann_claim=False)))
