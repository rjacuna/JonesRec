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

theorem column_1_alias (v N Y Z : K) :
    (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 1 =
      (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 0 := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [row, selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp

theorem column_16_alias (v N Y Z : K) :
    (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 16 =
      (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 0 := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [row, selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp

theorem column_17_alias (v N Y Z : K) :
    (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 17 =
      (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 0 := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [row, selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp

/-- All four original serialized columns in class00 consume the same proved
arithmetic identity and the complete saved quotient row. -/
theorem actual_class00 [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (j : Fin 44)
    (hj : j=0 ∨ j=1 ∨ j=16 ∨ j=17) :
    PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) j =
      PhysicalSecondScalarAssembly811.momentRow v (v^n) ((v^k2)^2)
        (row v (v^n) ((v^k3)^2)) j := by
  have h := actual_zero_coefficient v hv n k2 k3
  rcases hj with rfl | rfl | rfl | rfl
  · exact h
  · unfold PhysicalSecondScalarAssembly811.momentRow
    rw [column_1_alias]
    exact h
  · unfold PhysicalSecondScalarAssembly811.momentRow
    rw [column_16_alias]
    exact h
  · unfold PhysicalSecondScalarAssembly811.momentRow
    rw [column_17_alias]
    exact h

theorem column_24_zero (v N Y Z : K) :
    (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 24 = 0 := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [row, selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp

theorem column_25_zero (v N Y Z : K) :
    (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 25 = 0 := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [row, selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp

theorem column_36_zero (v N Y Z : K) :
    (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 36 = 0 := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [row, selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp

theorem column_37_zero (v N Y Z : K) :
    (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 37 = 0 := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [row, selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp

theorem actual_class24 (v N Y Z : K) (j : Fin 44)
    (hj : j=24 ∨ j=25 ∨ j=36 ∨ j=37) :
    PhysicalCoupledColorDecomposition811.originalFirstRow44 v N Y Z j =
      PhysicalSecondScalarAssembly811.momentRow v N Y (row v N Z) j := by
  unfold PhysicalSecondScalarAssembly811.momentRow
  rcases hj with rfl | rfl | rfl | rfl
  · rw [column_24_zero]; rfl
  · rw [column_25_zero]; rfl
  · rw [column_36_zero]; rfl
  · rw [column_37_zero]; rfl

#print axioms actual_class24
#print axioms actual_class00
#print axioms column_zero
#print axioms actual_zero_coefficient
end JonesRec.Holonomic.PhysicalSecondQuotientContraction811
