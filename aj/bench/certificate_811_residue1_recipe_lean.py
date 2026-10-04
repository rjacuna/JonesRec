"""Export the immutable sparse channel-one residue and exact coefficient bindings."""
import json
from pathlib import Path
from certificate_811_third_core_common_denominator_lean import poly,emit
ROOT=Path(__file__).resolve().parents[2]
def main():
 source=ROOT/'out/holonomic_source/parallel_811/actual_integrated_third_core_eliminator_families.json'
 r=json.loads(source.read_text())['rows'][1];assert r['family']=='residue' and r['channel']==1
 dest=ROOT/'lean/JonesRec/Holonomic/ThirdSourceTensorResidue1Recipe811.lean'
 if dest.exists():raise FileExistsError(dest)
 lines=['import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C2.ActualCoefficient','namespace JonesRec.Holonomic.ThirdSourceTensorResidue1Recipe811','open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811','open scoped BigOperators','noncomputable section','variable {K : Type*} [Field K]','set_option maxRecDepth 100000']
 for role,size in [('selected',65),('linear',22),('zero',22)]:
  rows=[i for i,c in r[role]];n=len(rows);lines.append(f'def {role}Rows : Fin {n} → Fin {size} := !['+','.join(map(str,rows))+']')
  vals=[]
  for i,c in r[role]:
   pair=['Recon.PolynomialCircuit.eval ![v,N,Z,1] '+emit(poly([[e+[0],a] for e,a in c[part]])) for part in ['numerator','denominator']]
   vals.append('('+pair[0]+')/('+pair[1]+')')
  lines.append(f'def {role}Weights (v N Z : K) : Fin {n} → K := !['+',\n'.join(vals)+']')
 packet=json.loads((ROOT/'out/holonomic_source/parallel_811/actual_integrated_third_core_common_denominators_R1C2.json').read_text())['rows'][0]
 for j,t in enumerate(packet['terms']):
  if t['role']=='negative_target':continue
  role=t['role'].replace('_recipe','');idx=[i for i,c in r[role]].index(t['index'])
  lines.extend([f'theorem column2_{role}{t["index"]} (v N Z Y : K) : {role}Weights v N Z {idx} = ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C2.ActualCoefficient.coefficient v N Z Y {j} := by','  rfl',f'#print axioms column2_{role}{t["index"]}'])
 lines.extend(['def combined (v N Y Z : K) (j : Fin 22) : K :=','  (∑ i, selectedWeights v N Z i * coreSelected v N Y (selectedRows i) j) +','  (∑ i, linearWeights v N Z i * coreWeight 0 v N Y Z (linearRows i) j) +','  (∑ i, zeroWeights v N Z i * coreWeight 1 v N Y Z (zeroRows i) j)','end','end JonesRec.Holonomic.ThirdSourceTensorResidue1Recipe811'])
 dest.write_text('\n'.join(lines)+'\n')
if __name__=='__main__':main()
