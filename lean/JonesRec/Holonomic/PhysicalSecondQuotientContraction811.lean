import JonesRec.Holonomic.PhysicalSecondQuotientRow811
import JonesRec.Holonomic.PhysicalSecondScalarAssembly811

namespace JonesRec.Holonomic.PhysicalSecondQuotientContraction811
open PhysicalSecondQuotientRow811 PhysicalSecondLocalInputBinding811
open ThirdSourceMoments811
open scoped BigOperators
variable {K : Type*} [Field K]
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem column_zero (v N Y Z : K) :
    (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 0 =
      value0 v N Z * selectedMatrix130 v N Y 0 0 +
      value1 v N Z * selectedMatrix130 v N Y 10 0 := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [row, selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp

theorem actual_zero_coefficient [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) :
    PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) 0 =
      PhysicalSecondScalarAssembly811.momentRow v (v^n) ((v^k2)^2)
        (row v (v^n) ((v^k3)^2)) 0 := by
  unfold PhysicalSecondScalarAssembly811.momentRow
  rw [column_zero, value0_binding v (v^n) ((v^k2)^2) ((v^k3)^2),
    value1_binding v (v^n) ((v^k2)^2) ((v^k3)^2)]
  exact actual_zero_moment_balance v hv n k2 k3

#print axioms column_zero
#print axioms actual_zero_coefficient
end JonesRec.Holonomic.PhysicalSecondQuotientContraction811
