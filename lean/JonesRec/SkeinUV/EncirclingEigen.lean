import JonesRec.SkeinUV.EncirclingTrace
import JonesRec.SkeinUV.EncirclingScalar

namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] [DecidableEq K] (T : TLCat.{u} K)
open JonesRec.SkeinUV.Encircling

noncomputable def meridianTraceTerm (A : K) (n c : ℕ) : K :=
  if Adm n 1 c then JW.Δ T.δ c *
    (Engine.twist A n 1 c true * Engine.twist A 1 n c true) else 0

theorem meridian_trace_channels (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0)
    (hδA : HδB T A) (hδ : T.δ≠0) (n : ℕ) (hΔ : ∀ k, JW.Δ T.δ k≠0) :
    T.tr n (T.encircle A n)=∑ c ∈ Finset.range (n+2), T.meridianTraceTerm A n c := by
  rw [T.meridian_trace_fusion A hA hδA hδ n hΔ]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases ha : Adm n 1 c
  · have ht : T.θg n 1 c≠0 := by
      rw [T.θg_engine A hA h4 hδA hδ ha (fun k _ => hΔ k)]
      exact engine_theta_ne_zero A
        (qint_ne_zero_of_Δ A hA h4 hδA (L:=n+c+3) (fun k _ => hΔ k)) ha (by omega)
    simp only [meridianTraceTerm,if_pos ha]
    field_simp
  · have hz : T.θg n 1 c=0 := by
      rw [θg,T.Vg_eq_zero ha,T.comp_zero,map_zero]
    simp [meridianTraceTerm,ha,hz]

theorem meridian_trace_succ (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0)
    (hδA : HδB T A) (hδ : T.δ≠0) (m : ℕ) (hΔ : ∀ k, JW.Δ T.δ k≠0) :
    T.tr (m+1) (T.encircle A (m+1)) =
      Engine.loop A (m+2)*A^(2*((m+1):ℤ)) + Engine.loop A m*A^(-2*((m+1):ℤ)-4) := by
  rw [T.meridian_trace_channels A hA h4 hδA hδ (m+1) hΔ]
  rw [Finset.sum_eq_add_of_mem (m+2) m (by simp) (by simp only [Finset.mem_range]; omega) (by omega)]
  · have ht : Adm (m+1) 1 (m+2) := (unit_channel _ _).mpr (Or.inl rfl)
    have hb : Adm (m+1) 1 m := (unit_channel _ _).mpr (Or.inr ⟨by omega, rfl⟩)
    simp only [meridianTraceTerm,if_pos ht,if_pos hb,twist_swap A (m+1) 1,
      twist_top,twist_bottom,Δ_eq_loop' A hA h4 hδA]
    rw [← zpow_add₀ hA,neg_mul_neg,← zpow_add₀ hA]
    congr 2 <;> congr 1 <;> push_cast <;> ring
  · intro c hc hn
    have ha : ¬ Adm (m+1) 1 c := by rw [unit_channel]; omega
    simp [meridianTraceTerm,ha]

theorem meridian_trace_eigen (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0)
    (hδA : HδB T A) (hδ : T.δ≠0) (n : ℕ) (hΔ : ∀ k, JW.Δ T.δ k≠0) :
    T.tr n (T.encircle A n)=(-Engine.casimir A n)*JW.Δ T.δ n := by
  cases n with
  | zero =>
    rw [T.meridian_trace_channels A hA h4 hδA hδ 0 hΔ]
    norm_num [Finset.sum_range_succ,meridianTraceTerm,Adm,Engine.twist,Engine.casimir,JW.Δ]
    rw [hδA]
    simp [zpow_neg]
  | succ m =>
    rw [T.meridian_trace_succ A hA h4 hδA hδ m hΔ,trace_scalar_succ A hA h4,
      Δ_eq_loop' A hA h4 hδA]

/-- The native cup/double-crossing/cap meridian acts by the exact production
eigenvalue on the color-n projector. No eigenvalue assumption is supplied. -/
theorem encircle_eigen (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0)
    (hδA : HδB T A) (hδ : T.δ≠0) (n : ℕ) (hΔ : ∀ k, JW.Δ T.δ k≠0) :
    T.encircle A n=(-Engine.casimir A n) • T.f n n := by
  obtain ⟨c,hc⟩ := T.encircle_scalar A n hδ hΔ
  have hh := T.meridian_trace_eigen A hA h4 hδA hδ n hΔ
  rw [hc,map_smul,T.tr_f n n hδ le_rfl (fun k _ => hΔ k)] at hh
  simp only [Nat.sub_self,pow_zero,one_mul,smul_eq_mul] at hh
  have he : c= -Engine.casimir A n := (mul_right_cancel₀ (hΔ n)) hh
  rw [hc,he]

end JonesRec.TLC.TLCat
#print axioms JonesRec.TLC.TLCat.encircle_eigen

namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] [DecidableEq K] (T : TLCat.{u} K)

/-- Reversing the crossing convention gives the same unoriented meridian. -/
theorem encircle_inverse (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0)
    (hδA : HδB T A) (hδ : T.δ≠0) (n : ℕ) (hΔ : ∀ k, JW.Δ T.δ k≠0) :
    T.encircle A⁻¹ n=T.encircle A n := by
  have hi : (A⁻¹)^(2:ℤ)-(A⁻¹)^(-2:ℤ)≠0 := by
    simp only [inv_zpow',neg_neg]
    exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h4))
  rw [T.encircle_eigen A⁻¹ (inv_ne_zero hA) hi (HδB.inv T hδA) hδ n hΔ,
    T.encircle_eigen A hA h4 hδA hδ n hΔ]
  congr 1
  simp only [Engine.casimir,inv_zpow',neg_neg,add_comm]

end JonesRec.TLC.TLCat
#print axioms JonesRec.TLC.TLCat.encircle_inverse
