import JonesRec.Holonomic.ThirdSourceTensorUnit18AllColumns811
import JonesRec.Holonomic.ThirdSourceTensorTopFamilyFiniteAll811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit18Finite811
open ThirdSourceTensorUnit18Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open ThirdSourceTensorCoreFinite811 ThirdSourceTensorTopFamilyFiniteAll811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem actual_contraction (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k3<n) (f : Fin 22 → K) :
    (∑ i, selectedWeights v (v^n) ((v^k3)^2) i *
      dotProduct (coreSelected v (v^n) ((v^k2)^2) (selectedRows i)) f) +
    (∑ i, linearWeights v (v^n) ((v^k3)^2) i *
      dotProduct (coreWeight 0 v (v^n) ((v^k2)^2) ((v^k3)^2) (linearRows i)) f) +
    (∑ i, zeroWeights v (v^n) ((v^k3)^2) i *
      dotProduct (coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) (zeroRows i)) f) =
    ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2) * f 3 := by
  have h := congrArg (fun r : Fin 22 → K => dotProduct r f)
    (ThirdSourceTensorUnit18AllColumns811.actual_combined_vector v n k2 k3 hk)
  simp only [combined,dotProduct,add_mul,Finset.sum_add_distrib,
    Finset.sum_mul,← mul_assoc,← Finset.mul_sum] at h
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i =>
    linearWeights v (v^n) ((v^k3)^2) i *
      coreWeight 0 v (v^n) ((v^k2)^2) ((v^k3)^2) (linearRows i) j * f j),
    Finset.sum_comm (f := fun j i => zeroWeights v (v^n) ((v^k3)^2) i *
      coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) (zeroRows i) j * f j)] at h
  simpa only [dotProduct,Pi.single_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.mul_sum,mul_assoc] using h

private theorem weighted_sum {a : Type*} [Fintype a] (n : ℕ)
    (w : a → K) (f : ℕ → a → K) :
    (∑ k ∈ Finset.range (n+1), ∑ i, w i * f k i) =
      ∑ i, w i * ∑ k ∈ Finset.range (n+1), f k i := by
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- Actual unit-family finite relation, retaining both original contracted faces. -/
theorem actual_finite (v : K) [Ore.QGeneric v] (n k3 : ℕ)
    (hk : k3<n) (e : Fin 2) :
    (∑ i, selectedWeights v (v^n) ((v^k3)^2) i *
      selectedMoment v n k3 e (selectedRows i)) +
    (∑ i, linearWeights v (v^n) ((v^k3)^2) i *
      primitiveBoundary 0 v n k3 e (linearRows i)) +
    (∑ i, zeroWeights v (v^n) ((v^k3)^2) i *
      primitiveBoundary 1 v n k3 e (zeroRows i)) =
    ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2) *
      (∑ k2 ∈ Finset.range (n+1), sourceSlice v n k2 k3 e 3) := by
  have h := Finset.sum_congr (s₁ := Finset.range (n+1)) rfl
    (fun k2 _ => actual_contraction v n k2 k3 hk (sourceSlice v n k2 k3 e))
  simp only [Finset.sum_add_distrib, weighted_sum, ← Finset.mul_sum] at h
  simpa only [selectedMoment, primitiveBoundary,
    ThirdSourceTensorCoreFinite811.actual_finite] using h

#print axioms actual_finite
#print axioms actual_contraction
end
end JonesRec.Holonomic.ThirdSourceTensorUnit18Finite811
