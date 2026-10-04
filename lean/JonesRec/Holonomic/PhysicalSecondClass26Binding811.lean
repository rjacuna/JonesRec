import JonesRec.Holonomic.PhysicalSecondClass26MatrixBinding811
import JonesRec.Holonomic.PhysicalSecondClass26QuotientBinding811
import JonesRec.Holonomic.PhysicalSecondFluxZeroClasses811
namespace JonesRec.Holonomic.PhysicalSecondClass26Binding811
open JonesRec.Skein.K811PhysicalSecondLocal26Data811 PhysicalSecondPrimitiveData811
open PhysicalSecondSelectedM811.Assembly PhysicalSecondSelectedM811.Data
open PhysicalSecondClass26PrimitiveBinding811 PhysicalSecondClass26MatrixBinding811
open PhysicalSecondClass26QuotientBinding811
open scoped BigOperators
variable {K : Type*} [Field K]
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem selected_contraction (v N Y Z : K) :
    (∑ i : Fin 32, shiftedOriginalPrimitiveRow v N Y Z (sourceRows32 i) *
      selectedMatrix v N Y Z i 26) = originalNode21 v N Y Z + originalNode33 v N Y Z + originalNode45 v N Y Z := by
  simp only [originalNode21, originalNode33, originalNode45,
    primitive19_alias, primitive31_alias, primitive43_alias,
    matrix20_alias, matrix32_alias, matrix44_alias]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [shiftedOriginalPrimitiveRow, originalPrimitiveRow, sourceRows32, selectedMatrix,
    row02, row03, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row18, row19, row22, row23, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row38, row39, row40, row41, row42, row43,
    rowIds02, rowIds03, rowIds06, rowIds07, rowIds08, rowIds09, rowIds10, rowIds11, rowIds12, rowIds13, rowIds14, rowIds15, rowIds18, rowIds19, rowIds22, rowIds23, rowIds26, rowIds27, rowIds28, rowIds29, rowIds30, rowIds31, rowIds32, rowIds33, rowIds34, rowIds35, rowIds38, rowIds39, rowIds40, rowIds41, rowIds42, rowIds43]
  simp [add_assoc]

theorem actual_local_balance [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) :
    PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) 26 =
      PhysicalSecondScalarAssembly811.momentRow v (v^n) ((v^k2)^2)
        (PhysicalSecondQuotientRow811.row v (v^n) ((v^k3)^2)) 26 +
      (Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^(k2+1))^2) ((v^k3)^2))
        (SecondSourceAssembly811.serializedMatrix v n k2 k3)) 26 -
      originalPrimitiveRow v (v^n) ((v^k2)^2) ((v^k3)^2) 26 := by
  rw [PhysicalSecondFluxZeroClasses811.actual_selected_contraction v n k2 k3 hk,
    selected_contraction, actual_quotient_terms]
  have ha := JonesRec.Skein.K811PhysicalSecondLocal26Assembly811.literal_coefficient_at v hv n k2 k3 hk
  change (0 : K) = _
  change _ = _ + _ - originalPrimitive8 _ _ _ _
  rw [← primitive54_alias]
  simp only [originalSignedTerms, originalNode0, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero] at ha
  linear_combination -ha

#print axioms actual_local_balance
theorem selected_contraction_twenty_seven (v N Y Z : K) :
    (∑ i : Fin 32, shiftedOriginalPrimitiveRow v N Y Z (sourceRows32 i) *
      selectedMatrix v N Y Z i 27) = originalNode21 v N Y Z + originalNode33 v N Y Z + originalNode45 v N Y Z := by
  simp only [originalNode21, originalNode33, originalNode45,
    primitive19_alias, primitive31_alias, primitive43_alias,
    matrix20_alias, matrix32_alias, matrix44_alias]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [shiftedOriginalPrimitiveRow, originalPrimitiveRow, sourceRows32, selectedMatrix,
    row02, row03, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row18, row19, row22, row23, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row38, row39, row40, row41, row42, row43,
    rowIds02, rowIds03, rowIds06, rowIds07, rowIds08, rowIds09, rowIds10, rowIds11, rowIds12, rowIds13, rowIds14, rowIds15, rowIds18, rowIds19, rowIds22, rowIds23, rowIds26, rowIds27, rowIds28, rowIds29, rowIds30, rowIds31, rowIds32, rowIds33, rowIds34, rowIds35, rowIds38, rowIds39, rowIds40, rowIds41, rowIds42, rowIds43]
  simp [add_assoc]
theorem moment_twenty_seven (v N Y Z : K) :
    PhysicalSecondScalarAssembly811.momentRow v N Y (PhysicalSecondQuotientRow811.row v N Z) 27 =
    PhysicalSecondScalarAssembly811.momentRow v N Y (PhysicalSecondQuotientRow811.row v N Z) 26 := by
  unfold PhysicalSecondScalarAssembly811.momentRow
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [PhysicalSecondQuotientRow811.row, ThirdSourceMoments811.selectedMatrix130,
    ThirdSourceMoments811.momentCoordinates, ThirdSourceMoments811.originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp [add_assoc]

theorem actual_local_balance_twenty_seven [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) :
    PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) 27 =
      PhysicalSecondScalarAssembly811.momentRow v (v^n) ((v^k2)^2)
        (PhysicalSecondQuotientRow811.row v (v^n) ((v^k3)^2)) 27 +
      (Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^(k2+1))^2) ((v^k3)^2))
        (SecondSourceAssembly811.serializedMatrix v n k2 k3)) 27 -
      originalPrimitiveRow v (v^n) ((v^k2)^2) ((v^k3)^2) 27 := by
  have h := actual_local_balance v hv n k2 k3 hk
  rw [PhysicalSecondFluxZeroClasses811.actual_selected_contraction v n k2 k3 hk,
    selected_contraction] at h
  rw [PhysicalSecondFluxZeroClasses811.actual_selected_contraction v n k2 k3 hk,
    selected_contraction_twenty_seven, moment_twenty_seven]
  exact h

#print axioms actual_local_balance_twenty_seven

end JonesRec.Holonomic.PhysicalSecondClass26Binding811
