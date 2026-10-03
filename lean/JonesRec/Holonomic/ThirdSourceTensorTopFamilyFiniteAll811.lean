import JonesRec.Holonomic.ThirdSourceTensorTopFamilyAssemblyAll811

namespace JonesRec.Holonomic.ThirdSourceTensorTopFamilyFiniteAll811
open ThirdSourceTensorTopFamilyAssemblyAll811 ThirdSourceTensorCanonicalBinding811
open ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCoreFinite811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_row_contraction (family : Fin 6) (v N Y Z : K) (f : Fin 22 → K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hProjection : ThirdSourceGuard811.ProjectionRegular v N Z) :
    ThirdSourceTensorNodeAffine811.a1 v N Z / Y * f (ThirdSourceTensorR2C5Actual811.evenColumn family) +
      ThirdSourceTensorNodeAffine811.b1 v N Z / Y * f (ThirdSourceTensorR2C5Actual811.oddColumn family) =
    E 0 v N Y Z * dotProduct (coreSelected v N Y (ThirdSourceTensorR2C4Actual811.familySelected1 family)) f +
    E 1 v N Y Z * dotProduct (coreSelected v N Y (ThirdSourceTensorR2C4Actual811.familySelected2 family)) f +
    O 0 v N Y Z * dotProduct (coreSelected v N Y (ThirdSourceTensorR2C5Actual811.selectedRow family)) f +
    E 2 v N Y Z * dotProduct (coreWeight 0 v N Y Z (ThirdSourceTensorR2C5Actual811.evenColumn family)) f +
    O 2 v N Y Z * dotProduct (coreWeight 0 v N Y Z (ThirdSourceTensorR2C5Actual811.oddColumn family)) f +
    E 3 v N Y Z * dotProduct (coreWeight 1 v N Y Z (ThirdSourceTensorR2C5Actual811.evenColumn family)) f +
    O 4 v N Y Z * dotProduct (coreWeight 1 v N Y Z (ThirdSourceTensorR2C5Actual811.oddColumn family)) f := by
  have h := congrArg (fun r : Fin 22 → K => dotProduct r f)
    (actual_coefficient_row family v N Y Z hOuter hMoment hY hProjection)
  simp only [combinedRow,targetRow,dotProduct,add_mul,ite_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← mul_assoc,← Finset.mul_sum] at h
  simpa only [dotProduct,Finset.mul_sum,mul_assoc] using h.symm

def selectedMoment (v : K) (n k3 : ℕ) (e : Fin 2) (r : Fin 65) : K :=
  ∑ k2 ∈ Finset.range (n+1), dotProduct
    (coreSelected v (v^n) ((v^k2)^2) r) (sourceSlice v n k2 k3 e)

def primitiveBoundary (kind : Fin 2) (v : K) (n k3 : ℕ) (e : Fin 2) (r : Fin 22) : K :=
    dotProduct (coreProduct kind v (v^n) ((v^n)^2) ((v^k3)^2) r)
      (sourceSlice v n n k3 e) -
    SecondSourceTwoPrimitive811.actualFlux kind v n 0 k3 (finProdFinEquiv (r,e))

/-- Actual finite-source residual identity; the two original contracted faces
remain visible in each primitiveBoundary. -/
theorem actual_finite_residue (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk3 : k3 < n) (e : Fin 2) :
    (∑ k2 ∈ Finset.range (n+1), (
      ThirdSourceTensorNodeAffine811.a1 v (v^n) ((v^k3)^2) / ((v^k2)^2) * sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family) +
      ThirdSourceTensorNodeAffine811.b1 v (v^n) ((v^k3)^2) / ((v^k2)^2) * sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family))) =
    E 0 v (v^n) 1 ((v^k3)^2) * selectedMoment v n k3 e (ThirdSourceTensorR2C4Actual811.familySelected1 family) +
    E 1 v (v^n) 1 ((v^k3)^2) * selectedMoment v n k3 e (ThirdSourceTensorR2C4Actual811.familySelected2 family) +
    O 0 v (v^n) 1 ((v^k3)^2) * selectedMoment v n k3 e (ThirdSourceTensorR2C5Actual811.selectedRow family) +
    E 2 v (v^n) 1 ((v^k3)^2) * primitiveBoundary 0 v n k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family) +
    O 2 v (v^n) 1 ((v^k3)^2) * primitiveBoundary 0 v n k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family) +
    E 3 v (v^n) 1 ((v^k3)^2) * primitiveBoundary 1 v n k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family) +
    O 4 v (v^n) 1 ((v^k3)^2) * primitiveBoundary 1 v n k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family) := by
  have hOuter : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k3)^2) := by
    simpa using ThirdSourceIndex811.regular_at v n 0 k3 hk3
  have hProjection : ThirdSourceGuard811.ProjectionRegular v (v^n) ((v^k3)^2) := by
    simpa [pow_mul,Nat.mul_comm] using ThirdSourceGuard811.projection_regular_at v hv n k3
  have hpoint (k2 : ℕ) (hk2 : k2 ∈ Finset.range (n+1)) :=
    actual_row_contraction family v (v^n) ((v^k2)^2) ((v^k3)^2)
      (sourceSlice v n k2 k3 e) hOuter (ThirdSourceMoments811.regular_at v n k2)
      (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero)) hProjection
  have hsum := Finset.sum_congr rfl hpoint
  simp only [E,O,ThirdSourceTensorR2C4Actual811.coefficient_independent,
    ThirdSourceTensorR2C5Actual811.coefficient_independent] at hsum
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,selectedMoment,
    primitiveBoundary,ThirdSourceTensorCoreFinite811.actual_finite] using hsum
#print axioms actual_row_contraction
#print axioms actual_finite_residue
end
end JonesRec.Holonomic.ThirdSourceTensorTopFamilyFiniteAll811
