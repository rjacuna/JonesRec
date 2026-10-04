import JonesRec.Holonomic.PhysicalSecondClass30MatrixBinding811
import JonesRec.Holonomic.PhysicalSecondClass30QuotientBinding811
import JonesRec.Holonomic.PhysicalSecondFluxZeroClasses811
namespace JonesRec.Holonomic.PhysicalSecondClass30Binding811
open JonesRec.Skein.K811PhysicalSecondLocal30Data811 PhysicalSecondPrimitiveData811
open PhysicalSecondSelectedM811.Assembly PhysicalSecondSelectedM811.Data
open PhysicalSecondClass30PrimitiveBinding811 PhysicalSecondClass30MatrixBinding811
open PhysicalSecondClass30QuotientBinding811
open scoped BigOperators
variable {K : Type*} [Field K]
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem selected_contraction (v N Y Z : K) :
    (∑ i : Fin 32, shiftedOriginalPrimitiveRow v N Y Z (sourceRows32 i) *
      selectedMatrix v N Y Z i 30) = originalNode22 v N Y Z + originalNode34 v N Y Z + originalNode46 v N Y Z + originalNode57 v N Y Z + originalNode69 v N Y Z + originalNode85 v N Y Z := by
  simp only [originalNode22, originalNode34, originalNode46, originalNode57, originalNode69, originalNode85,
    primitive20_alias, primitive32_alias, primitive44_alias, primitive56_alias, primitive67_alias, primitive83_alias,
    matrix21_alias, matrix33_alias, matrix45_alias, matrix68_alias, matrix84_alias]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [shiftedOriginalPrimitiveRow, originalPrimitiveRow, sourceRows32, selectedMatrix,
    row02, row03, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row18, row19, row22, row23, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row38, row39, row40, row41, row42, row43,
    rowIds02, rowIds03, rowIds06, rowIds07, rowIds08, rowIds09, rowIds10, rowIds11, rowIds12, rowIds13, rowIds14, rowIds15, rowIds18, rowIds19, rowIds22, rowIds23, rowIds26, rowIds27, rowIds28, rowIds29, rowIds30, rowIds31, rowIds32, rowIds33, rowIds34, rowIds35, rowIds38, rowIds39, rowIds40, rowIds41, rowIds42, rowIds43]
  simp [add_assoc]

theorem input_alias (v N Y Z : K) :
    originalNode2 v N Y Z = PhysicalSecondLocal00Data811.p2 v N Y Z /
      PhysicalSecondLocal00Data811.p3 v N Y Z := by
  unfold originalNode2 p2 p3 PhysicalSecondLocal00Data811.p2 PhysicalSecondLocal00Data811.p3
  congr 1 <;> ring

theorem actual_local_balance [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) :
    PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) 30 =
      PhysicalSecondScalarAssembly811.momentRow v (v^n) ((v^k2)^2)
        (PhysicalSecondQuotientRow811.row v (v^n) ((v^k3)^2)) 30 +
      (Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^(k2+1))^2) ((v^k3)^2))
        (SecondSourceAssembly811.serializedMatrix v n k2 k3)) 30 -
      originalPrimitiveRow v (v^n) ((v^k2)^2) ((v^k3)^2) 30 := by
  rw [PhysicalSecondFluxZeroClasses811.actual_selected_contraction v n k2 k3 hk,
    selected_contraction, actual_quotient_terms]
  have hi := PhysicalSecondLocalInputBinding811.actual_input_zero v hv n k2 k3
  have ha := JonesRec.Skein.K811PhysicalSecondLocal30Assembly811.literal_coefficient_at v hv n k2 k3 hk
  rw [← input_alias] at hi
  change originalNode2 _ _ _ _ = PhysicalCoupledColorDecomposition811.originalFirstRow44 _ _ _ _ 30 at hi
  rw [← hi]
  change _ = _ + _ - originalPrimitive9 _ _ _ _
  rw [← primitive97_alias]
  simp only [originalSignedTerms, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero] at ha
  linear_combination -ha

#print axioms actual_local_balance
theorem selected_contraction_thirty_one (v N Y Z : K) :
    (∑ i : Fin 32, shiftedOriginalPrimitiveRow v N Y Z (sourceRows32 i) *
      selectedMatrix v N Y Z i 31) = originalNode22 v N Y Z + originalNode34 v N Y Z + originalNode46 v N Y Z + originalNode57 v N Y Z + originalNode69 v N Y Z + originalNode85 v N Y Z := by
  simp only [originalNode22, originalNode34, originalNode46, originalNode57, originalNode69, originalNode85,
    primitive20_alias, primitive32_alias, primitive44_alias, primitive56_alias, primitive67_alias, primitive83_alias,
    matrix21_alias, matrix33_alias, matrix45_alias, matrix68_alias, matrix84_alias]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [shiftedOriginalPrimitiveRow, originalPrimitiveRow, sourceRows32, selectedMatrix,
    row02, row03, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row18, row19, row22, row23, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row38, row39, row40, row41, row42, row43,
    rowIds02, rowIds03, rowIds06, rowIds07, rowIds08, rowIds09, rowIds10, rowIds11, rowIds12, rowIds13, rowIds14, rowIds15, rowIds18, rowIds19, rowIds22, rowIds23, rowIds26, rowIds27, rowIds28, rowIds29, rowIds30, rowIds31, rowIds32, rowIds33, rowIds34, rowIds35, rowIds38, rowIds39, rowIds40, rowIds41, rowIds42, rowIds43]
  simp [add_assoc]
theorem moment_thirty_one (v N Y Z : K) :
    PhysicalSecondScalarAssembly811.momentRow v N Y (PhysicalSecondQuotientRow811.row v N Z) 31 =
    PhysicalSecondScalarAssembly811.momentRow v N Y (PhysicalSecondQuotientRow811.row v N Z) 30 := by
  unfold PhysicalSecondScalarAssembly811.momentRow
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [PhysicalSecondQuotientRow811.row, ThirdSourceMoments811.selectedMatrix130,
    ThirdSourceMoments811.momentCoordinates, ThirdSourceMoments811.originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp [add_assoc]

theorem actual_local_balance_thirty_one [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) :
    PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) 31 =
      PhysicalSecondScalarAssembly811.momentRow v (v^n) ((v^k2)^2)
        (PhysicalSecondQuotientRow811.row v (v^n) ((v^k3)^2)) 31 +
      (Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^(k2+1))^2) ((v^k3)^2))
        (SecondSourceAssembly811.serializedMatrix v n k2 k3)) 31 -
      originalPrimitiveRow v (v^n) ((v^k2)^2) ((v^k3)^2) 31 := by
  have h := actual_local_balance v hv n k2 k3 hk
  rw [PhysicalSecondFluxZeroClasses811.actual_selected_contraction v n k2 k3 hk,
    selected_contraction] at h
  rw [PhysicalSecondFluxZeroClasses811.actual_selected_contraction v n k2 k3 hk,
    selected_contraction_thirty_one, moment_thirty_one]
  exact h

#print axioms actual_local_balance_thirty_one

end JonesRec.Holonomic.PhysicalSecondClass30Binding811
