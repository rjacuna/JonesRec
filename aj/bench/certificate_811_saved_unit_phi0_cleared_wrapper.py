"""Assemble the checked cleared identities without expanding fraction products."""
import json
from pathlib import Path
from certificate_811_third_core_common_denominator_lean import poly
from certificate_811_target_born_dense_lean import emit
ROOT=Path(__file__).resolve().parents[2]
def main():
 d=json.loads((ROOT/'out/holonomic_source/parallel_811/actual_saved_unit_phi0_clear_0_zero_19.json').read_text());r=d['binding'];ns='JonesRec.Holonomic.SavedUnitPhi0Bindings811.Channel00Zero19Cleared'
 terms={'originalNum':r['original']['numerator'],'originalDen':r['original']['denominator'],'unitNum':r['unit']['numerator'],'unitDen':r['unit']['denominator'],'residueNum':r['residue']['numerator'],'multiplier':d['multipliers']['unit']}
 lines=[f'import {ns}.Denominator',f'import {ns}.Numerator','import Mathlib.Tactic',f'namespace {ns}','noncomputable section','variable {K : Type*} [Field K]','set_option maxRecDepth 100000','set_option maxHeartbeats 1000000']
 for k,t in terms.items():lines.append(f'def {k} (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] '+emit(poly([[e+[0],c] for e,c in t])))
 lines += ['theorem denominator_binding (v N Z : K) : unitDen v N Z * multiplier v N Z = originalDen v N Z := by','  have h := Denominator.checked v N Z (1:K)','  change unitDen v N Z * multiplier v N Z + (((-1 : ℤ) : K))*originalDen v N Z = 0 at h','  linear_combination h','theorem numerator_binding (v N Z : K) : unitNum v N Z * multiplier v N Z + residueNum v N Z = originalNum v N Z := by','  have h := Numerator.checked v N Z (1:K)','  change unitNum v N Z * multiplier v N Z + residueNum v N Z + (((-1 : ℤ) : K))*originalNum v N Z = 0 at h','  linear_combination h','theorem coefficient_binding (v N Z : K)','    (ho : originalDen v N Z ≠ 0) (hu : unitDen v N Z ≠ 0) :','    originalNum v N Z / originalDen v N Z =','      unitNum v N Z / unitDen v N Z + residueNum v N Z / originalDen v N Z := by','  have h : unitNum v N Z / unitDen v N Z =','      (unitNum v N Z * multiplier v N Z) / originalDen v N Z := by','    apply (div_eq_div_iff hu ho).2','    rw [← denominator_binding v N Z]','    ring','  rw [← numerator_binding v N Z, add_div, ← h]','#print axioms coefficient_binding','end',f'end {ns}']
 p=ROOT/'lean/JonesRec/Holonomic/SavedUnitPhi0Bindings811/Channel00Zero19Cleared/Actual.lean'
 if p.exists():raise FileExistsError(p)
 p.write_text('\n'.join(lines)+'\n')
if __name__=='__main__':main()
