import JonesRec.Recon.RationalCircuit
-- Portable proposal SHA256 f1d6d53394097aaf30506b60fb2ef41c916786d97212c4c9e1183d54edc248d1
namespace JonesRec.Holonomic.PhysicalReductionOffset1BornLowerCoordinate0
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def node0 : Recon.RationalCircuit.Expr 3 := (.mul (.int 0) (.inv (.add (.int 0) (.int (1)))))
def output : Recon.RationalCircuit.Expr 3 := node0
def numerator : Recon.PolynomialCircuit.Expr 3 := (Recon.RationalCircuit.fraction output).1
theorem cleared_numerator_zero {R : Type*} [CommRing R] (xs : Fin 3 → R) :
    Recon.PolynomialCircuit.eval xs numerator = 0 := by
  exact Recon.PolynomialCircuit.check_sound numerator 1 1 [1] 0 (by decide +kernel) xs
/-- Arithmetic only: original leaf guards and actual-source bindings remain separate. -/
theorem rational_output_zero {K : Type*} [Field K] (xs : Fin 3 → K)
    (h : Recon.RationalCircuit.Regular xs output) :
    Recon.RationalCircuit.eval xs output = 0 := by
  have hs := (Recon.RationalCircuit.fraction_sound xs output h).1
  change Recon.RationalCircuit.eval xs output =
    Recon.PolynomialCircuit.eval xs numerator / _ at hs
  rw [cleared_numerator_zero, zero_div] at hs
  exact hs
#print axioms cleared_numerator_zero
#print axioms rational_output_zero
end JonesRec.Holonomic.PhysicalReductionOffset1BornLowerCoordinate0
