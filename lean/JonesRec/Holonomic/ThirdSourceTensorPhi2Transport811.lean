import JonesRec.Holonomic.ThirdSourceTensorPhi2MissingFinite811
import JonesRec.Holonomic.ThirdSourceTensorPhi1Actual811

/-! Future second-moment rows follow from the checked weighted missing odd
moment, without dividing by its coefficient. Both actual tensor leaves and
both primitive boundaries are retained. -/
namespace JonesRec.Holonomic.ThirdSourceTensorPhi2Transport811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorOriginalBinding811
open ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCoreFinite811
open ThirdSourceTensorNodeAffine811 ThirdSourceMoments811 ThirdCoupledSource811
open ThirdSourceTensorTopFamilyFiniteAll811 ThirdSourceTensorPhi1Finite811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev secondEven (family : Fin 6) : Fin 65 := ThirdSourceTensorR2C4Actual811.familySelected1 family

theorem second_even_binding (family : Fin 6) (v N Y : K) :
    coreSelected v N Y (secondEven family) = fun s =>
      if s=ThirdSourceTensorR2C5Actual811.evenColumn family then literalShape v N Y 2 else 0 := by
  fin_cases family <;> rfl

theorem second_shape_affine (v N Y a b : K) (h : Regular v N Y) (hY : Y ≠ 0) :
    literalShape v N Y 2*(a+b/Y) =
      (a+v^2*b)*literalShape v N Y 2-v^2*(b/Y) := by
  change (v^2/(v^2*Y-1))*(a+b/Y)=(a+v^2*b)*(v^2/(v^2*Y-1))-v^2*(b/Y)
  field_simp [h.self,hY] <;> ring

theorem actual_even_second_moment (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) :
    actualQuotient130 v n k3 (finProdFinEquiv (secondEven family,e)) =
      ∑ k2 ∈ Finset.range (n+1), literalShape v (v^n) ((v^k2)^2) 2*
        sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family) := by
  rw [← ThirdSourceTensorPhi1Finite811.actual_selected_moment]
  unfold selectedMoment
  simp_rw [second_even_binding]
  simp [dotProduct,ite_mul]

def missingCertificate (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : K :=
    ThirdSourceTensorPhi2MissingFinite811.C 0 v (v^n) 1 ((v^k3)^2)*
      actualQuotient130 v n k3 (finProdFinEquiv (ThirdSourceTensorR2C5Actual811.selectedRow family,e))+
    ThirdSourceTensorPhi2MissingFinite811.C 1 v (v^n) 1 ((v^k3)^2)*
      primitiveBoundary 0 v n k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family)+
    ThirdSourceTensorPhi2MissingFinite811.C 2 v (v^n) 1 ((v^k3)^2)*
      primitiveBoundary 1 v n k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family)

def transportedSecond (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : K :=
  ∑ k2 ∈ Finset.range (n+1), literalShape v (v^n) ((v^k2)^2) 2*
    ((a0 v (v^n) ((v^k3)^2)+a1 v (v^n) ((v^k3)^2)/((v^k2)^2))*
      sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family)+
     (b0 v (v^n) ((v^k3)^2)+b1 v (v^n) ((v^k3)^2)/((v^k2)^2))*
      sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family))

def secondRowCertificate (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : K :=
    (a0 v (v^n) ((v^k3)^2)+v^2*a1 v (v^n) ((v^k3)^2))*
      actualQuotient130 v n k3 (finProdFinEquiv (secondEven family,e))+
    missingCertificate family v n k3 e-v^2*residueCertificate family v n k3 e

theorem actual_second_finite (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk3 : k3<n) (e : Fin 2) :
    transportedSecond family v n k3 e = secondRowCertificate family v n k3 e := by
  have hpoint (k2 : ℕ) :
    literalShape v (v^n) ((v^k2)^2) 2*
      ((a0 v (v^n) ((v^k3)^2)+a1 v (v^n) ((v^k3)^2)/((v^k2)^2))*
        sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family)+
       (b0 v (v^n) ((v^k3)^2)+b1 v (v^n) ((v^k3)^2)/((v^k2)^2))*
        sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family)) =
    (a0 v (v^n) ((v^k3)^2)+v^2*a1 v (v^n) ((v^k3)^2))*
      (literalShape v (v^n) ((v^k2)^2) 2*sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family))+
    (b0 v (v^n) ((v^k3)^2)+v^2*b1 v (v^n) ((v^k3)^2))*
      (literalShape v (v^n) ((v^k2)^2) 2*sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family))-
    v^2*(a1 v (v^n) ((v^k3)^2)/((v^k2)^2)*sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.evenColumn family)+
      b1 v (v^n) ((v^k3)^2)/((v^k2)^2)*sourceSlice v n k2 k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family)) := by
    rw [mul_add,← mul_assoc,← mul_assoc]
    rw [second_shape_affine _ _ _ _ _ (regular_at v n k2) (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero)),
      second_shape_affine _ _ _ _ _ (regular_at v n k2) (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero))]
    ring
  have hsum := Finset.sum_congr (s₁ := Finset.range (n+1)) (s₂ := Finset.range (n+1)) rfl
    (fun k2 _ => hpoint k2)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hsum
  have hr := actual_finite_residue family v hv n k3 hk3 e
  simp only [Finset.sum_add_distrib] at hr
  rw [← actual_even_second_moment,
    ThirdSourceTensorPhi2MissingFinite811.actual_missing_second_moment family v hv n k3 hk3 e,hr] at hsum
  simpa only [transportedSecond,secondRowCertificate,missingCertificate,residueCertificate] using hsum

theorem actual_future_second (family : Fin 6) (v : K) [Ore.QGeneric v]
    (n k3 : ℕ) (hk3 : k3<n) (e : Fin 2) :
    actualQuotient130 v n (k3+1) (finProdFinEquiv (secondEven family,e)) =
      normalizedLeaf v (v^n) ((v^k3)^2) e 0*transportedSecond family v n k3 0+
      normalizedLeaf v (v^n) ((v^k3)^2) e 1*transportedSecond family v n k3 1 := by
  rw [actual_even_second_moment]
  simp_rw [ThirdSourceTensorPhi1Actual811.family_even_pair,
    ThirdSourceTensorPhi1Actual811.actual_source_slice_shift v n _ k3 hk3,
    ThirdSourceTensorPhi1Transport811.core_even_contraction _ _ _ _ _ _ (ThirdSourceIndex811.regular_at v n _ k3 hk3)]
  simp_rw [← ThirdSourceTensorPhi1Actual811.family_even_pair]
  have hodd : finProdFinEquiv (ThirdSourceTensorTopDiagonalReuse811.diagonalNode family,(1 : Fin 2)) =
      ThirdSourceTensorR2C5Actual811.oddColumn family := by fin_cases family <;> rfl
  simp_rw [hodd]
  simp only [transportedSecond,mul_add,Finset.sum_add_distrib]
  simp_rw [mul_left_comm (literalShape v (v^n) _ 2)]
  simp only [← Finset.mul_sum]

def secondCoupled (family : Fin 6) (e : Fin 2) : Fin 174 :=
  (![![62,63],![64,65],![78,79],![80,81],![82,83],![84,85]] : Fin 6 → Fin 2 → Fin 174) family e

theorem second_coupled_index (family : Fin 6) (e : Fin 2) :
    secondCoupled family e = (finProdFinEquiv (secondEven family,e)).castAdd 44 := by
  fin_cases family <;> fin_cases e <;> rfl

theorem actual_future_coupled_certificate (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk3 : k3<n) (e : Fin 2) :
    actualCoupled174 v n (k3+1) (secondCoupled family e) =
      normalizedLeaf v (v^n) ((v^k3)^2) e 0*secondRowCertificate family v n k3 0+
      normalizedLeaf v (v^n) ((v^k3)^2) e 1*secondRowCertificate family v n k3 1 := by
  rw [second_coupled_index]
  have h := actual_future_second family v n k3 hk3 e
  rw [actual_second_finite family v hv n k3 hk3 0,
    actual_second_finite family v hv n k3 hk3 1] at h
  simpa [actualCoupled174] using h

#print axioms second_shape_affine
#print axioms actual_second_finite
#print axioms actual_future_coupled_certificate
end
end JonesRec.Holonomic.ThirdSourceTensorPhi2Transport811
