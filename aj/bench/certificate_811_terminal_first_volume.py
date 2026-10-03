#!/usr/bin/env python3
"""Bind the two literal effective rows to the actual seven-volume source."""
import hashlib,json
from pathlib import Path
from certificate_811_terminal_first_shift import ROOT,SOURCE,PIN,ATOMS,write,header
NS='JonesRec.Holonomic.TerminalFirstVolumeBinding811'
DIRECTORY=ROOT/'lean/JonesRec/Holonomic/TerminalFirstVolumeBinding811'

def main():
 if hashlib.sha256(SOURCE.read_bytes()).hexdigest()!=PIN:raise ValueError('Original recipe changed')
 DIRECTORY.mkdir(parents=True,exist_ok=True)
 lines=header(['JonesRec.Holonomic.TerminalFirstDeltaBinding811.Denominators','JonesRec.Holonomic.TerminalFirstFinite811'],NS+'.Denominators')
 for i in [66,67,69]:
  lines += [f'theorem binding{i} (v N X : K) :',f'    eval ![v,N,X] originalDenominator{i}=denominatorProduct{i} v N X := by',f'  simp [originalDenominator{i},denominatorProduct{i},TerminalFirstGuards811.factor_binding,eval] <;> ring',f'#print axioms binding{i}']
 lines+=['end',f'end {NS}.Denominators'];write(DIRECTORY/'Denominators.lean',lines)
 for r,z,eff,gids in [(0,0,12,[66]),(0,1,13,[66,67]),(1,1,30,[69])]:
  name=f'R{r}C{z}'
  lines=header([NS+'.Denominators'],NS+'.'+name)+['open scoped Matrix BigOperators','theorem volume_binding (v N X : K) (h : Regular v N X) :',f'    effectiveIntegrand2 v N X {r} {z}=',f'      TerminalFirstFinite811.volumeRow2 v N X (fun i : Fin 7 => scalarConstraint2x8 v N {r} i.castSucc) {z} := by']
  for i,expr in enumerate(ATOMS):
   if i==14:continue
   lines += [f'  have f{i} : {expr} ≠ 0 := by',f'    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero {i} (by decide)']
  lines += [f'  have qe : originalValue v N X {eff}=eval ![v,N,X] originalNumerator{eff}/denominatorProduct{eff} v N X := by',f'    change eval ![v,N,X] originalNumerator{eff}/eval ![v,N,X] originalDenominator{eff} = _',f'    rw [TerminalFirstDeltaBinding811.Denominators.binding{eff}]','  have q64 := TerminalFirstBindings811.original_one v N 1']
  for i in gids:
   lines += [f'  have q{i} : originalValue v N 1 {i}=eval ![v,N,1] originalNumerator{i}/denominatorProduct{i} v N 1 := by',f'    change eval ![v,N,1] originalNumerator{i}/eval ![v,N,1] originalDenominator{i} = _',f'    rw [Denominators.binding{i}]']
  defs=['effectiveIntegrand2','effectiveIntegrand2Ids','effectiveIntegrand2Ids0','effectiveIntegrand2Ids1','TerminalFirstFinite811.volumeRow2','TerminalFirstFinite811.volumeRow4','TerminalFirstFinite811.incidentPair','TerminalFirstState811.retainedVolume','ThirdEndpointSource811.originalShape','ThirdEndpointSource811.originalIncident','Boundary13State811.incident','TerminalFirstState811.negativeEmbedding','TerminalFirstState811.pairBits','finProdFinEquiv','Fin.divNat','Fin.modNat','Matrix.vecMul','dotProduct','Fin.sum_univ_succ','scalarConstraint2x8','scalarConstraint2x8Ids','scalarConstraint2x8Ids0','scalarConstraint2x8Ids1','valueOpt','qe','q64']+['q'+str(i) for i in gids]
  lines+=['  simp ['+','.join(defs)+']','  simp ['+','.join(f'originalNumerator{i},denominatorProduct{i}' for i in [eff]+gids)+',TerminalFirstGuards811.factor_binding,eval]','  field_simp (discharger := first','    | field_simp_discharge']
  lines += [f'    | (convert f{i} using 1 <;> ring)' for i in range(20) if i!=14]
  lines += [f'    | (convert neg_ne_zero.mpr f{i} using 1 <;> ring)' for i in range(20) if i!=14]
  lines += ['  )','  ring_nf','  all_goals',
    '    have hself : 1-v^2*X ≠ 0 := by convert neg_ne_zero.mpr f1 using 1 <;> ring',
    '    have hmix : -1+v^4*X*N^2 ≠ 0 := by convert f4 using 1 <;> ring',
    '    field_simp [hself,hmix] <;> ring',
    '#print axioms volume_binding','end',f'end {NS}.{name}']
  write(DIRECTORY/(name+'.lean'),lines)
 defs=[d for d in defs if not d.startswith('q')]
 lines=header([NS+'.'+m for m in ['R0C0','R0C1','R1C1']],NS)+['open scoped Matrix BigOperators',
  'theorem volume_binding (v N X : K) (h : Regular v N X) (r : Fin 2) :',
  '    effectiveIntegrand2 v N X r=',
  '      TerminalFirstFinite811.volumeRow2 v N X (fun i : Fin 7 => scalarConstraint2x8 v N r i.castSucc) := by',
  '  funext c','  fin_cases r <;> fin_cases c',
  '  · exact R0C0.volume_binding v N X h','  · exact R0C1.volume_binding v N X h',
  '  · simp ['+','.join(defs)+']','  · exact R1C1.volume_binding v N X h',
  '#print axioms volume_binding','end',f'end {NS}']
 write(DIRECTORY.parent/'TerminalFirstVolumeBinding811.lean',lines)
 print(json.dumps({'source':PIN,'ann_all_proved':False}))
if __name__=='__main__':main()
