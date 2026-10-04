import JonesRec.Holonomic.PhysicalSecondClass38MatrixBinding811
import JonesRec.Holonomic.PhysicalSecondClass38QuotientBinding811
import JonesRec.Holonomic.PhysicalSecondFluxZeroClasses811
namespace JonesRec.Holonomic.PhysicalSecondClass38Binding811
open JonesRec.Skein.K811PhysicalSecondLocal38Data811 PhysicalSecondPrimitiveData811
open PhysicalSecondSelectedM811.Assembly PhysicalSecondSelectedM811.Data
open PhysicalSecondClass38PrimitiveBinding811 PhysicalSecondClass38MatrixBinding811
open PhysicalSecondClass38QuotientBinding811
open scoped BigOperators
variable {K : Type*} [Field K]
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem selected_contraction (v N Y Z : K) :
    (∑ i : Fin 32, shiftedOriginalPrimitiveRow v N Y Z (sourceRows32 i) *
      selectedMatrix v N Y Z i 38) = originalNode15 v N Y Z + originalNode27 v N Y Z + originalNode39 v N Y Z + originalNode55 v N Y Z := by
  simp only [originalNode15, originalNode27, originalNode39, originalNode55,
    primitive13_alias, primitive25_alias, primitive37_alias, primitive53_alias,
    matrix14_alias, matrix26_alias, matrix38_alias, matrix54_alias]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [shiftedOriginalPrimitiveRow, originalPrimitiveRow, sourceRows32, selectedMatrix,
    row02, row03, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row18, row19, row22, row23, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row38, row39, row40, row41, row42, row43,
    rowIds02, rowIds03, rowIds06, rowIds07, rowIds08, rowIds09, rowIds10, rowIds11, rowIds12, rowIds13, rowIds14, rowIds15, rowIds18, rowIds19, rowIds22, rowIds23, rowIds26, rowIds27, rowIds28, rowIds29, rowIds30, rowIds31, rowIds32, rowIds33, rowIds34, rowIds35, rowIds38, rowIds39, rowIds40, rowIds41, rowIds42, rowIds43]
  simp [add_assoc]

theorem actual_local_balance [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) :
    PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) 38 =
      PhysicalSecondScalarAssembly811.momentRow v (v^n) ((v^k2)^2)
        (PhysicalSecondQuotientRow811.row v (v^n) ((v^k3)^2)) 38 +
      (Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^(k2+1))^2) ((v^k3)^2))
        (SecondSourceAssembly811.serializedMatrix v n k2 k3)) 38 -
      originalPrimitiveRow v (v^n) ((v^k2)^2) ((v^k3)^2) 38 := by
  rw [PhysicalSecondFluxZeroClasses811.actual_selected_contraction v n k2 k3 hk,
    selected_contraction, moment_38_zero]
  have ha := JonesRec.Skein.K811PhysicalSecondLocal38Assembly811.literal_coefficient_at v hv n k2 k3 hk
  change (0 : K) = _
  change _ = _ + _ - originalPrimitive11 _ _ _ _
  rw [← primitive67_alias]
  simp only [originalSignedTerms, originalNode0, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero] at ha
  linear_combination -ha

#print axioms actual_local_balance
theorem selected_contraction_thirty_nine (v N Y Z : K) :
    (∑ i : Fin 32, shiftedOriginalPrimitiveRow v N Y Z (sourceRows32 i) *
      selectedMatrix v N Y Z i 39) = originalNode15 v N Y Z + originalNode27 v N Y Z + originalNode39 v N Y Z + originalNode55 v N Y Z := by
  simp only [originalNode15, originalNode27, originalNode39, originalNode55,
    primitive13_alias, primitive25_alias, primitive37_alias, primitive53_alias,
    matrix14_alias, matrix26_alias, matrix38_alias, matrix54_alias]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [shiftedOriginalPrimitiveRow, originalPrimitiveRow, sourceRows32, selectedMatrix,
    row02, row03, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row18, row19, row22, row23, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row38, row39, row40, row41, row42, row43,
    rowIds02, rowIds03, rowIds06, rowIds07, rowIds08, rowIds09, rowIds10, rowIds11, rowIds12, rowIds13, rowIds14, rowIds15, rowIds18, rowIds19, rowIds22, rowIds23, rowIds26, rowIds27, rowIds28, rowIds29, rowIds30, rowIds31, rowIds32, rowIds33, rowIds34, rowIds35, rowIds38, rowIds39, rowIds40, rowIds41, rowIds42, rowIds43]
  simp [add_assoc]
theorem moment_thirty_nine (v N Y Z : K) :
    PhysicalSecondScalarAssembly811.momentRow v N Y (PhysicalSecondQuotientRow811.row v N Z) 39 =
    PhysicalSecondScalarAssembly811.momentRow v N Y (PhysicalSecondQuotientRow811.row v N Z) 38 := by
  rw [moment_39_zero, moment_38_zero]

theorem actual_local_balance_thirty_nine [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) :
    PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) 39 =
      PhysicalSecondScalarAssembly811.momentRow v (v^n) ((v^k2)^2)
        (PhysicalSecondQuotientRow811.row v (v^n) ((v^k3)^2)) 39 +
      (Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^(k2+1))^2) ((v^k3)^2))
        (SecondSourceAssembly811.serializedMatrix v n k2 k3)) 39 -
      originalPrimitiveRow v (v^n) ((v^k2)^2) ((v^k3)^2) 39 := by
  have h := actual_local_balance v hv n k2 k3 hk
  rw [PhysicalSecondFluxZeroClasses811.actual_selected_contraction v n k2 k3 hk,
    selected_contraction] at h
  rw [PhysicalSecondFluxZeroClasses811.actual_selected_contraction v n k2 k3 hk,
    selected_contraction_thirty_nine, moment_thirty_nine]
  exact h

#print axioms actual_local_balance_thirty_nine

end JonesRec.Holonomic.PhysicalSecondClass38Binding811
