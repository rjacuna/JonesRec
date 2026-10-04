import JonesRec.Skein.K811PhysicalFirstCompactAliases
import JonesRec.Holonomic.PhysicalCoupledColorDecomposition811
namespace JonesRec.Skein.K811PhysicalFirstRow44
open K811PhysicalFirstCompactAliases Holonomic.PhysicalCoupledColorDecomposition811
open Holonomic.PhysicalFirstLiteral811 Holonomic.PhysicalColorCompact811 Holonomic.PhysicalFirstColor811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
def literalFirst44 (v N Y Z : K) : Fin 44 → K := ![compact0 v N Y Z,compact0 v N Y Z,compact0 v N Y Z,compact0 v N Y Z,compact1 v N Y Z,compact1 v N Y Z,compact1 v N Y Z,compact1 v N Y Z,compact0 v N Y Z,compact0 v N Y Z,compact0 v N Y Z,compact0 v N Y Z,compact1 v N Y Z,compact1 v N Y Z,compact1 v N Y Z,compact1 v N Y Z,compact0 v N Y Z,compact0 v N Y Z,compact0 v N Y Z,compact0 v N Y Z,compact1 v N Y Z,compact1 v N Y Z,compact1 v N Y Z,compact1 v N Y Z,0,0,0,0,compact0 v N Y Z,compact0 v N Y Z,compact0 v N Y Z,compact0 v N Y Z,compact1 v N Y Z,compact1 v N Y Z,compact1 v N Y Z,compact1 v N Y Z,0,0,0,0,compact2 v N Y Z,compact2 v N Y Z,compact2 v N Y Z,compact2 v N Y Z]
theorem actual_first44 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) :
    originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) =
      literalFirst44 v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have h := first_regular_at v n k2 k3
  have h0 := compact0_source v (v^n) ((v^k2)^2) ((v^k3)^2) h
  have h1 := compact1_source v (v^n) ((v^k2)^2) ((v^k3)^2) h
  have h2 := compact2_source v (v^n) ((v^k2)^2) ((v^k3)^2) h
  funext j
  unfold originalFirstRow44
  rw [actual_row_coefficients]
  fin_cases j <;> norm_num [firstRow,firstCoefficients,literalFirst44,finProdFinEquiv,Fin.divNat,Fin.modNat,h0,h1,h2]
#print axioms actual_first44
end
end JonesRec.Skein.K811PhysicalFirstRow44
