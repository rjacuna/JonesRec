"""Export one shared unit17 recovery recipe and checked-column coherence goals."""
import json
from pathlib import Path
from certificate_811_third_core_common_denominator_lean import poly, emit
ROOT = Path(__file__).resolve().parents[2]

def main():
    src = ROOT/'out/holonomic_source/parallel_811/actual_integrated_third_core_eliminator_families.json'
    r = json.loads(src.read_text())['rows'][17]
    expected = {'selected':[28,30,34,36,38,44,46,52,54,56], 'linear':[5,7,15,17,19,21], 'zero':[1,3,5,7,9,11,13,15,17,19,21]}
    for role, rows in expected.items():
        assert [i for i,c in r[role]] == rows
    dest = ROOT/'lean/JonesRec/Holonomic/ThirdSourceTensorUnit17Recipe811.lean'
    if dest.exists(): raise FileExistsError(dest)
    lines = ['import JonesRec.Holonomic.ThirdSourceTensorUnit17Support811',
      'import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.ActualCoefficient',
      'import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C3.ActualCoefficient',
      'namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Recipe811',
      'open ThirdSourceTensorUnit17Support811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811',
      'open scoped BigOperators','noncomputable section','variable {K : Type*} [Field K]',
      'set_option maxRecDepth 100000','set_option maxHeartbeats 3000000']
    for role in expected:
        vals=[]
        for i,c in r[role]:
            pair=[]
            for part in ['numerator','denominator']:
                pair.append('Recon.PolynomialCircuit.eval ![v,N,Z,1] '+emit(poly([[e+[0],c] for e,c in c[part]])))
            vals.append('('+pair[0]+')/('+pair[1]+')')
        lines.append(f'def {role}Weights (v N Z : K) : Fin {len(vals)} → K := !['+',\n'.join(vals)+']')
    for col in [1,3]:
        packet=ROOT/f'out/holonomic_source/parallel_811/actual_integrated_third_core_common_denominators_R17C{col}.json'
        terms=json.loads(packet.read_text())['rows'][0]['terms']
        for j,t in enumerate(terms):
            if t['role']=='negative_target':continue
            role=t['role'].replace('_recipe','');i=expected[role].index(t['index'])
            lines += [f'theorem column{col}_{role}{t["index"]} (v N Z Y : K) :',
                      f'    {role}Weights v N Z {i} = ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C{col}.ActualCoefficient.coefficient v N Z Y {j} := by',
                      '  rfl',f'#print axioms column{col}_{role}{t["index"]}']
    lines += ['def combined (v N Y Z : K) (j : Fin 22) : K :=',
              '  (∑ i, selectedWeights v N Z i * coreSelected v N Y (selectedRows i) j) +',
              '  (∑ i, linearWeights v N Z i * coreWeight 0 v N Y Z (linearRows i) j) +',
              '  (∑ i, zeroWeights v N Z i * coreWeight 1 v N Y Z (zeroRows i) j)',
              'theorem combined_even (v N Y Z : K) (j : Fin 11) :',
              '    combined v N Y Z (finProdFinEquiv (j,(0:Fin 2))) = 0 := by',
              '  exact even_combination v N Y Z _ _ _ j',
              '#print axioms combined_even','end','end JonesRec.Holonomic.ThirdSourceTensorUnit17Recipe811']
    dest.write_text('\n'.join(lines)+'\n')
    print(dest)
if __name__=='__main__':main()
