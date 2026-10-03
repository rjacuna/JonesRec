import JonesRec.Holonomic.ThirdSourceTensorPhi1Transport811

namespace JonesRec.Holonomic.ThirdSourceTensorPhi1Finite811
open ThirdSourceTensorPhi1Transport811 ThirdSourceTensorCoreFinite811
open ThirdSourceTensorTopFamilyFiniteAll811 ThirdSourceTensorTopFamilyAssemblyAll811
open ThirdSourceTensorNodeAffine811 ThirdSourceMoments811
open ThirdSourceTensorSelectedBinding811 ThirdCoupledSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

def residueCertificate (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : K :=
    E 0 v (v^n) 1 ((v^k3)^2) * selectedMoment v n k3 e (ThirdSourceTensorR2C4Actual811.familySelected1 family) +
    E 1 v (v^n) 1 ((v^k3)^2) * selectedMoment v n k3 e (ThirdSourceTensorR2C4Actual811.familySelected2 family) +
    O 0 v (v^n) 1 ((v^k3)^2) * selectedMoment v n k3 e (ThirdSourceTensorR2C5Actual811.selectedRow family) +
    E 2 v (v^n) 1 ((v^k3)^2) * primitiveBoundary 0 v n k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family) +
    O 2 v (v^n) 1 ((v^k3)^2) * primitiveBoundary 0 v n k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family) +
    E 3 v (v^n) 1 ((v^k3)^2) * primitiveBoundary 1 v n k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family) +
    O 4 v (v^n) 1 ((v^k3)^2) * primitiveBoundary 1 v n k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family)

def transportedFirst (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : K :=
  ∑ k2 ∈ Finset.range (n+1),
    literalShape v (v^n) ((v^k2)^2) 1 *
      ((a0 v (v^n) ((v^k3)^2)+a1 v (v^n) ((v^k3)^2)/((v^k2)^2))*
          sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family)+
       (b0 v (v^n) ((v^k3)^2)+b1 v (v^n) ((v^k3)^2)/((v^k2)^2))*
          sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family))

theorem actual_selected_moment (v : K) (n k3 : ℕ) (e : Fin 2) (r : Fin 65) :
    selectedMoment v n k3 e r = actualQuotient130 v n k3 (finProdFinEquiv (r,e)) := by
  exact ThirdSourceTensorSelectedMomentSource811.actual_selected_moment v n k3 e r

theorem actual_first_even_moment (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) :
    selectedMoment v n k3 e (firstEven family) =
      ∑ k2 ∈ Finset.range (n+1), literalShape v (v^n) ((v^k2)^2) 1 *
        sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family) := by
  unfold selectedMoment
  simp_rw [first_even_binding]
  simp [dotProduct,ite_mul]

theorem actual_first_odd_moment (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) :
    selectedMoment v n k3 e (firstOdd family) =
      ∑ k2 ∈ Finset.range (n+1), literalShape v (v^n) ((v^k2)^2) 1 *
        sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family) := by
  unfold selectedMoment
  simp_rw [first_odd_binding]
  simp [dotProduct,ite_mul]

theorem actual_first_finite (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk3 : k3<n) (e : Fin 2) :
    transportedFirst family v n k3 e =
      (a0 v (v^n) ((v^k3)^2)+v^4*(v^n)^2*a1 v (v^n) ((v^k3)^2))*
        actualQuotient130 v n k3 (finProdFinEquiv (firstEven family,e))+
      (b0 v (v^n) ((v^k3)^2)+v^4*(v^n)^2*b1 v (v^n) ((v^k3)^2))*
        actualQuotient130 v n k3 (finProdFinEquiv (firstOdd family,e))-
      v^4*(v^n)^2*residueCertificate family v n k3 e := by
  have hpoint (k2 : ℕ) :
    literalShape v (v^n) ((v^k2)^2) 1 *
      ((a0 v (v^n) ((v^k3)^2)+a1 v (v^n) ((v^k3)^2)/((v^k2)^2))*
          sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family)+
       (b0 v (v^n) ((v^k3)^2)+b1 v (v^n) ((v^k3)^2)/((v^k2)^2))*
          sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family)) =
    (a0 v (v^n) ((v^k3)^2)+v^4*(v^n)^2*a1 v (v^n) ((v^k3)^2))*
      (literalShape v (v^n) ((v^k2)^2) 1*sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family))+
    (b0 v (v^n) ((v^k3)^2)+v^4*(v^n)^2*b1 v (v^n) ((v^k3)^2))*
      (literalShape v (v^n) ((v^k2)^2) 1*sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family))-
    v^4*(v^n)^2*(a1 v (v^n) ((v^k3)^2)/((v^k2)^2)*sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family)+
      b1 v (v^n) ((v^k3)^2)/((v^k2)^2)*sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family)) := by
    rw [mul_add]
    rw [← mul_assoc,← mul_assoc]
    rw [first_shape_affine _ _ _ _ _ (regular_at v n k2) (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero)),
      first_shape_affine _ _ _ _ _ (regular_at v n k2) (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero))]
    ring
  have hsum := Finset.sum_congr (s₁ := Finset.range (n+1)) (s₂ := Finset.range (n+1)) rfl
    (fun k2 _ => hpoint k2)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hsum
  have hr := actual_finite_residue family v hv n k3 hk3 e
  simp only [Finset.sum_add_distrib] at hr
  rw [← actual_first_even_moment,← actual_first_odd_moment,hr] at hsum
  simpa only [transportedFirst,actual_selected_moment,residueCertificate] using hsum

#print axioms actual_first_finite
end
end JonesRec.Holonomic.ThirdSourceTensorPhi1Finite811
