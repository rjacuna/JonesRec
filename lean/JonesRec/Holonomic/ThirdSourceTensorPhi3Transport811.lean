import JonesRec.Holonomic.ThirdSourceTensorPhi3Guard811

namespace JonesRec.Holonomic.ThirdSourceTensorPhi3Transport811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorOriginalBinding811
open ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCoreFinite811
open ThirdSourceTensorNodeAffine811 ThirdSourceMoments811 ThirdCoupledSource811
open ThirdSourceTensorTopFamilyFiniteAll811 ThirdSourceTensorPhi1Finite811
open ThirdSourceTensorPhi2Transport811 ThirdSourceTensorPhi3Guard811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev thirdEven (family : Fin 6) : Fin 65 := ThirdSourceTensorR2C4Actual811.familySelected2 family
abbrev thirdOdd (family : Fin 6) : Fin 65 := ThirdSourceTensorR2C5Actual811.selectedRow family

theorem third_even_binding (family : Fin 6) (v N Y : K) :
    coreSelected v N Y (thirdEven family) = fun s =>
      if s=ThirdSourceTensorR2C5Actual811.evenColumn family then literalShape v N Y 3 else 0 := by
  fin_cases family <;> rfl

theorem third_shape_affine (v N Y a b : K) (h : Regular v N Y) (hY : Y ≠ 0) :
    literalShape v N Y 3*(a+b/Y) = (a+v^2*b)*literalShape v N Y 3-
      v^4*b*literalShape v N Y 2+v^4*(b/Y) := by
  simp only [literalShape,fourth_denominator_factor]
  simp [literalNumerator,literalDenominator]
  field_simp [h.self,hY] <;> ring

theorem actual_even_third_moment (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) :
    actualQuotient130 v n k3 (finProdFinEquiv (thirdEven family,e)) =
      ∑ k2 ∈ Finset.range (n+1), literalShape v (v^n) ((v^k2)^2) 3*
        sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family) := by
  rw [← ThirdSourceTensorPhi1Finite811.actual_selected_moment]
  unfold selectedMoment
  simp_rw [third_even_binding]
  simp [dotProduct,ite_mul]

theorem actual_odd_third_moment (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) :
    actualQuotient130 v n k3 (finProdFinEquiv (thirdOdd family,e)) =
      ∑ k2 ∈ Finset.range (n+1), literalShape v (v^n) ((v^k2)^2) 3*
        sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family) := by
  rw [← ThirdSourceTensorPhi1Finite811.actual_selected_moment]
  unfold selectedMoment
  simp_rw [ThirdSourceTensorPhi2MissingFinite811.selected_odd_row]
  simp [dotProduct,ite_mul]

theorem actual_odd_second_recovery (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    (∑ k2 ∈ Finset.range (n+1), literalShape v (v^n) ((v^k2)^2) 2*
      sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family)) =
      missingCertificate family v n k3 e/B v (v^n) ((v^k3)^2) := by
  apply (eq_div_iff (B_ne_at v n k3 hk)).2
  simpa only [B,missingCertificate,mul_comm] using
    ThirdSourceTensorPhi2MissingFinite811.actual_missing_second_moment family v hv n k3 hk e

def transportedThird (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : K :=
  ∑ k2 ∈ Finset.range (n+1), literalShape v (v^n) ((v^k2)^2) 3*
    ((a0 v (v^n) ((v^k3)^2)+a1 v (v^n) ((v^k3)^2)/((v^k2)^2))*
      sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family)+
     (b0 v (v^n) ((v^k3)^2)+b1 v (v^n) ((v^k3)^2)/((v^k2)^2))*
      sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family))

def thirdRowCertificate (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : K :=
    (a0 v (v^n) ((v^k3)^2)+v^2*a1 v (v^n) ((v^k3)^2))*
      actualQuotient130 v n k3 (finProdFinEquiv (thirdEven family,e))+
    B v (v^n) ((v^k3)^2)*actualQuotient130 v n k3 (finProdFinEquiv (thirdOdd family,e))-
    (v^4*a1 v (v^n) ((v^k3)^2))*actualQuotient130 v n k3 (finProdFinEquiv (secondEven family,e))-
    (v^4*b1 v (v^n) ((v^k3)^2))*(missingCertificate family v n k3 e/B v (v^n) ((v^k3)^2))+
    v^4*residueCertificate family v n k3 e

theorem actual_third_finite (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    transportedThird family v n k3 e = thirdRowCertificate family v n k3 e := by
  have hpoint (k2 : ℕ) :
    literalShape v (v^n) ((v^k2)^2) 3*
      ((a0 v (v^n) ((v^k3)^2)+a1 v (v^n) ((v^k3)^2)/((v^k2)^2))*
        sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family)+
       (b0 v (v^n) ((v^k3)^2)+b1 v (v^n) ((v^k3)^2)/((v^k2)^2))*
        sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family)) =
    (a0 v (v^n) ((v^k3)^2)+v^2*a1 v (v^n) ((v^k3)^2))*
      (literalShape v (v^n) ((v^k2)^2) 3*sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family))+
    (b0 v (v^n) ((v^k3)^2)+v^2*b1 v (v^n) ((v^k3)^2))*
      (literalShape v (v^n) ((v^k2)^2) 3*sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family))-
    (v^4*a1 v (v^n) ((v^k3)^2))*(literalShape v (v^n) ((v^k2)^2) 2*
      sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family))-
    (v^4*b1 v (v^n) ((v^k3)^2))*(literalShape v (v^n) ((v^k2)^2) 2*
      sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family))+
    v^4*(a1 v (v^n) ((v^k3)^2)/((v^k2)^2)*sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family)+
      b1 v (v^n) ((v^k3)^2)/((v^k2)^2)*sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family)) := by
    rw [mul_add,← mul_assoc,← mul_assoc]
    rw [third_shape_affine _ _ _ _ _ (regular_at v n k2) (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero)),
      third_shape_affine _ _ _ _ _ (regular_at v n k2) (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero))]
    ring
  have hsum := Finset.sum_congr (s₁ := Finset.range (n+1)) (s₂ := Finset.range (n+1)) rfl (fun k2 _ => hpoint k2)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hsum
  have hr := actual_finite_residue family v hv n k3 hk e
  simp only [Finset.sum_add_distrib] at hr
  rw [← actual_even_third_moment,← actual_odd_third_moment,← actual_even_second_moment,
    actual_odd_second_recovery family v hv n k3 hk e,hr] at hsum
  simpa only [transportedThird,thirdRowCertificate,B,residueCertificate] using hsum

theorem actual_future_third (family : Fin 6) (v : K) [Ore.QGeneric v]
    (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    actualQuotient130 v n (k3+1) (finProdFinEquiv (thirdEven family,e)) =
      normalizedLeaf v (v^n) ((v^k3)^2) e 0*transportedThird family v n k3 0+
      normalizedLeaf v (v^n) ((v^k3)^2) e 1*transportedThird family v n k3 1 := by
  rw [actual_even_third_moment]
  simp_rw [ThirdSourceTensorPhi1Actual811.family_even_pair,
    ThirdSourceTensorPhi1Actual811.actual_source_slice_shift v n _ k3 hk,
    ThirdSourceTensorPhi1Transport811.core_even_contraction _ _ _ _ _ _ (ThirdSourceIndex811.regular_at v n _ k3 hk)]
  simp_rw [← ThirdSourceTensorPhi1Actual811.family_even_pair]
  have hodd : finProdFinEquiv (ThirdSourceTensorTopDiagonalReuse811.diagonalNode family,(1 : Fin 2)) =
      ThirdSourceTensorR2C5Actual811.oddColumn family := by fin_cases family <;> rfl
  simp_rw [hodd]
  simp only [transportedThird,mul_add,Finset.sum_add_distrib]
  simp_rw [mul_left_comm (literalShape v (v^n) _ 3)]
  simp only [← Finset.mul_sum]

def thirdCoupled (family : Fin 6) (e : Fin 2) : Fin 174 :=
  (![![94,95],![98,99],![114,115],![118,119],![122,123],![126,127]] : Fin 6 → Fin 2 → Fin 174) family e

theorem third_coupled_index (family : Fin 6) (e : Fin 2) :
    thirdCoupled family e = (finProdFinEquiv (thirdEven family,e)).castAdd 44 := by
  fin_cases family <;> fin_cases e <;> rfl

theorem actual_future_coupled_certificate (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    actualCoupled174 v n (k3+1) (thirdCoupled family e) =
      normalizedLeaf v (v^n) ((v^k3)^2) e 0*thirdRowCertificate family v n k3 0+
      normalizedLeaf v (v^n) ((v^k3)^2) e 1*thirdRowCertificate family v n k3 1 := by
  rw [third_coupled_index]
  have h := actual_future_third family v n k3 hk e
  rw [actual_third_finite family v hv n k3 hk 0,actual_third_finite family v hv n k3 hk 1] at h
  simpa [actualCoupled174] using h

#print axioms third_shape_affine
#print axioms actual_odd_second_recovery
#print axioms actual_third_finite
#print axioms actual_future_coupled_certificate
end
end JonesRec.Holonomic.ThirdSourceTensorPhi3Transport811
