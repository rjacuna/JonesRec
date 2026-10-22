import JonesRec.SkeinUV.Instances.TrefoilEmptyData
import JonesRec.SkeinUV.GenericPeripheralField

namespace JonesRec.SkeinUV.Instances.TrefoilEmpty
open Matrix PeripheralAnnihilation AnnihilationCertificate
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

/-- No stored term is discarded by the declared order-two coefficient array. -/
theorem stored_order : ∀ term ∈ storedTerms, term.shift ≤ 2 := by decide

structure Regular (t m : Kˣ) : Prop where
  meridian : (m:K)-(m:K)⁻¹≠0
  step0 : (t:K)^4-(m:K)^2≠0
  step1 : (t:K)^8-(m:K)^2≠0
  leading : (t:K)^4-(m:K)^4≠0

private theorem denominator (t m : Kˣ) (d k : ℕ)
    (h : (t:K)^d-(m:K)^2≠0) :
    (t:K)^(k+d)-(m:K)^2*(t:K)^k≠0 := by
  have he : (t:K)^(k+d)-(m:K)^2*(t:K)^k =
      (t:K)^k*((t:K)^d-(m:K)^2) := by ring
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero t)) h

theorem matrix_binding (t m : Kˣ) (h : Regular t m) :
    actionMatrix t m=expectedMatrix t m := by
  rw [actionMatrix,prepared_mirror_formula t m _ _ h.meridian h.step0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U,V,rawU,rawV,expectedMatrix] <;>
    field_simp [h.step0,denominator t m 4 4 h.step0,
      denominator t m 4 6 h.step0,denominator t m 4 8 h.step0] <;> ring

theorem coefficient_binding (t m : Kˣ) : coeff t m=expectedCoeff t m := by
  funext i
  fin_cases i <;> norm_num [coeff,coefficients,storedTerms,Term.value,expectedCoeff] <;>
    field_simp <;> ring

theorem leading_nonzero (t m : Kˣ) (h : Regular t m) : coeff t m 2≠0 := by
  rw [coefficient_binding]
  have he : expectedCoeff t m 2 =
      (((t:K)^8-(m:K)^2)*((t:K)^4-(m:K)^4))/(t:K)^12 := by
    dsimp [expectedCoeff]
    congr 1
    ring
  rw [he]
  exact div_ne_zero (mul_ne_zero h.step1 h.leading) (pow_ne_zero _ (Units.ne_zero t))

theorem initial_binding (t m : Kˣ) :
    (witness t m).states 0=PeripheralAnnihilation.empty 2 (by decide) := by
  funext i
  fin_cases i <;> simp [witness,PeripheralAnnihilation.empty]

theorem orbit_links (t m : Kˣ) (h : Regular t m) (σ : K →+* K)
    (ht : σ (t:K)=(t:K)) (hm : σ (m:K)=(t:K)^(-2:ℤ)*(m:K)) :
    ∀ i : Fin 2, (witness t m).states ⟨i.val+1,by omega⟩ =
      advance σ (actionMatrix t m) ((witness t m).states ⟨i.val,by omega⟩) := by
  rw [matrix_binding t m h]
  intro i
  fin_cases i <;> funext k <;> fin_cases k <;>
    simp [witness,expectedMatrix,advance,advanceMap,dotProduct,
      Fin.sum_univ_succ,ht,hm,map_ofNat] <;>
    field_simp [denominator t m 4 4 h.step0,denominator t m 4 6 h.step0,
      denominator t m 4 8 h.step0,denominator t m 8 20 h.step1,
      denominator t m 8 22 h.step1,h.step0,h.step1] <;> ring

theorem residual_zero (t m : Kˣ) (h : Regular t m) :
    AnnihilationCertificate.residual (coeff t m) (witness t m)=0 := by
  rw [coefficient_binding]
  funext k
  fin_cases k <;>
    simp [AnnihilationCertificate.residual,expectedCoeff,witness,Fin.sum_univ_succ] <;>
    field_simp [denominator t m 4 4 h.step0,denominator t m 4 6 h.step0,
      denominator t m 4 8 h.step0,denominator t m 8 20 h.step1,
      denominator t m 8 22 h.step1,h.step0,h.step1] <;> ring

/-- The exact stored revision, imported peripheral matrices and every orbit
transition are checked. No annihilation equation is a hypothesis. -/
theorem certificate [DecidableEq K] (t m : Kˣ) (h : Regular t m) (σ : K →+* K)
    (ht : σ (t:K)=(t:K)) (hm : σ (m:K)=(t:K)^(-2:ℤ)*(m:K)) :
    AnnihilationCertificate.check σ (actionMatrix t m) (PeripheralAnnihilation.empty 2 (by decide))
      (coeff t m) (witness t m)=true := by
  apply decide_eq_true
  exact ⟨initial_binding t m,orbit_links t m h σ ht hm,
    leading_nonzero t m h,residual_zero t m h⟩

theorem annihilates_empty [DecidableEq K] (t m : Kˣ) (h : Regular t m) (σ : K →+* K)
    (ht : σ (t:K)=(t:K)) (hm : σ (m:K)=(t:K)^(-2:ℤ)*(m:K)) :
    (∑ i : Fin 3, coeff t m i • orbit σ (actionMatrix t m)
      (PeripheralAnnihilation.empty 2 (by decide)) i.val)=0 :=
  (AnnihilationCertificate.check_sound σ (actionMatrix t m) _ _ _
    (certificate t m h σ ht hm)).2

namespace Generic
open GenericPeripheralField
local instance : DecidableEq Values := Classical.decEq _

/-- All denominator conditions are proved for the actual field Q(t)(M). -/
theorem regular : Regular t m :=
  ⟨meridian_ne,gap_ne 4 2 (by decide),gap_ne 8 2 (by decide),gap_ne 4 4 (by decide)⟩

/-- Closed certificate: no geometric assumption or residual equality is an
input to the exact arithmetic check. Geometry identifies the imported U/V. -/
theorem verified :
    AnnihilationCertificate.check sigma (actionMatrix t m)
      (PeripheralAnnihilation.empty 2 (by decide)) (coeff t m) (witness t m)=true :=
  certificate t m regular sigma sigma_t sigma_m

/-- Stored trefoil operator revision 335 annihilates the empty coordinate
vector over Q(t)(M), using the imported U/V and the actual coefficient shift. -/
theorem stored_A_empty :
    (∑ k : Fin 3, coeff t m k • orbit sigma (actionMatrix t m)
      (PeripheralAnnihilation.empty 2 (by decide)) k.val)=0 :=
  annihilates_empty t m regular sigma sigma_t sigma_m

/-- The checked zero relation remains zero in any identified skein model. -/
theorem empty_skein_relation {S : Type*} [AddCommGroup S] [Module Values S]
    (realize : (Fin 2 → Values) →ₗ[Values] S) :
    (∑ k : Fin 3, coeff t m k • realize (orbit sigma (actionMatrix t m)
      (PeripheralAnnihilation.empty 2 (by decide)) k.val))=0 := by
  have h := congrArg realize stored_A_empty
  simpa only [map_sum,map_smul,map_zero] using h

end Generic

end
end JonesRec.SkeinUV.Instances.TrefoilEmpty

#print axioms JonesRec.SkeinUV.Instances.TrefoilEmpty.matrix_binding
#print axioms JonesRec.SkeinUV.Instances.TrefoilEmpty.certificate
#print axioms JonesRec.SkeinUV.Instances.TrefoilEmpty.annihilates_empty

#print axioms JonesRec.SkeinUV.Instances.TrefoilEmpty.Generic.verified
#print axioms JonesRec.SkeinUV.Instances.TrefoilEmpty.Generic.stored_A_empty

#print axioms JonesRec.SkeinUV.Instances.TrefoilEmpty.Generic.empty_skein_relation
