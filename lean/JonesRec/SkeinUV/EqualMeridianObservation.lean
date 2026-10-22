import JonesRec.SkeinUV.EncirclingProduction

/-! Equal-colour observations kill the difference of the two puncture
meridians. This is proved as an equality of the actual cup/crossing/cap TL
operators on the input vertex, before applying any exterior functional.
-/
namespace JonesRec.SkeinUV
open JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K] [DecidableEq K]

/-- The two punctures carry the same colour in production. Their meridians
therefore act by the same scalar on every allowed root-channel input. -/
theorem equal_meridian_input (T : TLCat.{u} K) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a root : ℕ) :
    T.comp (T.wrn a (T.encircle A a)) (T.Vg a a root)=
      T.comp ((T.shiftL a hδ).encircle A a) (T.Vg a a root) := by
  have hl : T.comp (T.wrn a (T.encircle A a)) (T.Vg a a root)=
      (-Engine.casimir A a) • T.Vg a a root := by
    rw [T.encircle_eigen A hA h4 hδA hδ a hΔ,T.wrn_smul,
      T.wrn_f a a a le_rfl,T.comp_smul_left,T.f_Vg a a root (fun k _ => hΔ k)]
  have hr : T.comp ((T.shiftL a hδ).encircle A a) (T.Vg a a root)=
      (-Engine.casimir A a) • T.Vg a a root := by
    rw [(T.shiftL a hδ).encircle_eigen A hA h4 hδA hδ a hΔ]
    rw [T.shiftL_f a hδ a a le_rfl]
    change T.comp ((-Engine.casimir A a) • T.fsh (a+a) a a) (T.Vg a a root)=_
    rw [T.comp_smul_left,T.fsh_Vg a a root (fun k _ => hΔ k)]
  exact hl.trans hr.symm

/-- Equality survives every surrounding tangle and every linear closure
functional. This is a global observation statement, not separation of the
full pre-attachment skein space. -/
theorem equal_meridian_observation (T : TLCat.{u} K) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a root target : ℕ)
    (exterior : T.Hom (a+a) target) (close : T.Hom root target →ₗ[K] K) :
    close (T.comp exterior (T.comp (T.wrn a (T.encircle A a)) (T.Vg a a root)))-
      close (T.comp exterior (T.comp ((T.shiftL a hδ).encircle A a) (T.Vg a a root)))=0 := by
  rw [equal_meridian_input T hδ A hA h4 hδA hΔ a root,sub_self]

end
end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.equal_meridian_input
#print axioms JonesRec.SkeinUV.equal_meridian_observation
