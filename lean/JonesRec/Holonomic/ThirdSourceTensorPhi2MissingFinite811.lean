import JonesRec.Holonomic.ThirdSourceTensorR11C5Actual811
import JonesRec.Holonomic.ThirdSourceTensorTopOddSupport811
import JonesRec.Holonomic.ThirdSourceTensorTopFamilyFiniteAll811
import JonesRec.Holonomic.ThirdSourceTensorSelectedMomentSource811

namespace JonesRec.Holonomic.ThirdSourceTensorPhi2MissingFinite811
open ThirdSourceTensorR11C5Actual811 ThirdSourceTensorCanonicalBinding811
open ThirdSourceTensorSelectedBinding811 ThirdSourceTensorR2C5Actual811
open ThirdSourceTensorTopFamilyFiniteAll811 ThirdSourceTensorCoreFinite811
open ThirdSourceTensorNodeAffine811 ThirdSourceMoments811 ThirdCoupledSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev C (i : Fin 3) (v N Y Z : K) : K :=
  ThirdSourceTensorR11C5Actual811.coefficient i v N Y Z

theorem selected_odd_row (family : Fin 6) (v N Y : K) :
    coreSelected v N Y (selectedRow family) =
      fun s => if s=oddColumn family then literalShape v N Y 3 else 0 := by
  fin_cases family <;> rfl

theorem actual_coefficient_row (family : Fin 6) (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z) (hMoment : ThirdSourceMoments811.Regular v N Y)
    (hY : Y ≠ 0) (hProjection : ThirdSourceGuard811.ProjectionRegular v N Z) :
    (fun s => C 0 v N Y Z * coreSelected v N Y (selectedRow family) s+
      C 1 v N Y Z * coreWeight 0 v N Y Z (oddColumn family) s+
      C 2 v N Y Z * coreWeight 1 v N Y Z (oddColumn family) s) =
    (fun s => if s=oddColumn family then (b0 v N Z+v^2*b1 v N Z)*literalShape v N Y 2 else 0) := by
  rw [selected_odd_row,ThirdSourceTensorTopOddSupport811.actual_odd_row 0,
    ThirdSourceTensorTopOddSupport811.actual_odd_row 1]
  funext s
  by_cases hs : s=oddColumn family
  · simp only [hs,if_true]
    have h := ThirdSourceTensorR11C5Actual811.actual_sixfold_balance family v N Y Z hOuter hMoment hY hProjection
    rw [selected_odd_row] at h
    simpa [C] using h
  · simp [hs]

theorem actual_row_contraction (family : Fin 6) (v N Y Z : K) (f : Fin 22 → K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z) (hMoment : ThirdSourceMoments811.Regular v N Y)
    (hY : Y ≠ 0) (hProjection : ThirdSourceGuard811.ProjectionRegular v N Z) :
    (b0 v N Z+v^2*b1 v N Z)*literalShape v N Y 2*f (oddColumn family) =
    C 0 v N Y Z*dotProduct (coreSelected v N Y (selectedRow family)) f+
    C 1 v N Y Z*dotProduct (coreWeight 0 v N Y Z (oddColumn family)) f+
    C 2 v N Y Z*dotProduct (coreWeight 1 v N Y Z (oddColumn family)) f := by
  have h := congrArg (fun r : Fin 22 → K => dotProduct r f)
    (actual_coefficient_row family v N Y Z hOuter hMoment hY hProjection)
  simp only [dotProduct,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,← mul_assoc] at h
  simpa only [dotProduct,Finset.mul_sum,mul_assoc,add_mul] using h.symm

/-- Eliminate the genuinely unretained odd second moment through actual source
laws. Both original primitive faces remain in primitiveBoundary. -/
theorem actual_missing_second_moment (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk3 : k3<n) (e : Fin 2) :
    (b0 v (v^n) ((v^k3)^2)+v^2*b1 v (v^n) ((v^k3)^2))*
      (∑ k2 ∈ Finset.range (n+1), literalShape v (v^n) ((v^k2)^2) 2*
        sourceSlice v n k2 k3 e (oddColumn family)) =
    C 0 v (v^n) 1 ((v^k3)^2)*actualQuotient130 v n k3 (finProdFinEquiv (selectedRow family,e))+
    C 1 v (v^n) 1 ((v^k3)^2)*primitiveBoundary 0 v n k3 e (oddColumn family)+
    C 2 v (v^n) 1 ((v^k3)^2)*primitiveBoundary 1 v n k3 e (oddColumn family) := by
  have hOuter : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k3)^2) := by
    simpa using ThirdSourceIndex811.regular_at v n 0 k3 hk3
  have hProjection : ThirdSourceGuard811.ProjectionRegular v (v^n) ((v^k3)^2) := by
    simpa [pow_mul,Nat.mul_comm] using ThirdSourceGuard811.projection_regular_at v hv n k3
  have hpoint (k2 : ℕ) (hk2 : k2 ∈ Finset.range (n+1)) :=
    actual_row_contraction family v (v^n) ((v^k2)^2) ((v^k3)^2)
      (sourceSlice v n k2 k3 e) hOuter (regular_at v n k2)
      (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero)) hProjection
  have hsum := Finset.sum_congr rfl hpoint
  simp only [C,ThirdSourceTensorR11C5Actual811.coefficient_independent] at hsum
  have hm : (∑ k2 ∈ Finset.range (n+1), dotProduct
      (coreSelected v (v^n) ((v^k2)^2) (selectedRow family))
      (sourceSlice v n k2 k3 e)) =
      actualQuotient130 v n k3 (finProdFinEquiv (selectedRow family,e)) :=
    ThirdSourceTensorSelectedMomentSource811.actual_selected_moment v n k3 e (selectedRow family)
  simp only [mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    ThirdSourceTensorCoreFinite811.actual_finite] at hsum
  rw [hm] at hsum
  simpa only [C,primitiveBoundary] using hsum

#print axioms actual_coefficient_row
#print axioms actual_missing_second_moment
end
end JonesRec.Holonomic.ThirdSourceTensorPhi2MissingFinite811
