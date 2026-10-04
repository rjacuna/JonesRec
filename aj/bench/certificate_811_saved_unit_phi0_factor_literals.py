"""Bind all exact factor-packet entries to the proved natural-domain guards."""
import json
from pathlib import Path
from certificate_811_third_core_common_denominator_lean import poly
from certificate_811_target_born_dense_lean import emit
ROOT=Path(__file__).resolve().parents[2]
def main():
 src=ROOT/'out/holonomic_source/parallel_811/actual_saved_unit_phi0_guard_factors.json';d=json.loads(src.read_text());vals=list(d['factors'].values());assert len(vals)==11
 dest=ROOT/'lean/JonesRec/Holonomic/SavedUnitPhi0FactorLiterals811.lean'
 if dest.exists():raise FileExistsError(dest)
 exprs=['Recon.PolynomialCircuit.eval ![v,N,Z,1] '+emit(poly([[e+[0],c] for e,c in p])) for p in vals]
 ns='JonesRec.Holonomic.SavedUnitPhi0FactorLiterals811'
 lines=['import JonesRec.Holonomic.SavedUnitPhi0Factors811','import JonesRec.Recon.PolynomialCircuit',f'namespace {ns}','noncomputable section','variable {K : Type*} [Field K]','def literal (v N Z : K) : Fin 11 → K := !['+',\n'.join(exprs)+']','theorem literal_binding (v N Z : K) (i : Fin 11) :','    literal v N Z i = SavedUnitPhi0Factors811.factor v N Z i := by','  fin_cases i <;> simp [literal,SavedUnitPhi0Factors811.factor,Recon.PolynomialCircuit.eval] <;> ring','theorem actual_literal_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)','    (n k : ℕ) (hk : k<n) (i : Fin 11) : literal v (v^n) ((v^k)^2) i ≠ 0 := by','  rw [literal_binding]','  exact SavedUnitPhi0Factors811.actual_factor_ne v hv n k hk i','#print axioms literal_binding','#print axioms actual_literal_ne','end',f'end {ns}']
 dest.write_text('\n'.join(lines)+'\n')
if __name__=='__main__':main()
