import JonesRec.Skein.RibbonFusionFraming

/-! Exact negative full-bundle framing correction for parallel ribbons.
The underlying knot/satellite transport is a separate geometric theorem. -/
namespace JonesRec.Skein
open JonesRec.TLC
variable {K : Type*} [Field K]

theorem ribbonScalar_inv (A : K) (n : ℕ) :
    ribbonScalar A⁻¹ n = (ribbonScalar A n)⁻¹ := by
  have hs : ((-1 : K)^n)⁻¹ = (-1 : K)^n := by
    rw [← inv_pow]; norm_num
  simp only [ribbonScalar, inv_pow, mul_inv_rev, hs, mul_comm]

noncomputable def negativeBundleTwist (T : TLCat K) (A : K) (a b : ℕ) :
    T.End (a+b) :=
  ((ribbonScalar A a * ribbonScalar A b)⁻¹) •
    T.comp (T.Xab A⁻¹ (a+b) 0 b a) (T.Xab A⁻¹ (a+b) 0 a b)

theorem actual_negative_bundle_framing (T : TLCat K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (a b c : ℕ) (ha : TLCat.Adm a b c)
    (hΔ : ∀ k ≤ a+b, JW.Δ T.δ k ≠ 0) :
    T.comp (negativeBundleTwist T A a b) (T.VgM (a+b) a b c) =
      (ribbonScalar A c)⁻¹ • T.VgM (a+b) a b c := by
  have h := actual_full_bundle_framing T A⁻¹ (inv_ne_zero hA) hδ.inv a b c ha hΔ
  simpa only [negativeBundleTwist, ribbonScalar_inv, mul_inv_rev, mul_comm] using h

/-- Any number of genuine negative full-bundle twists remains diagonal on
actual fusion channels. Four twists supply the stored plat writhe correction. -/
theorem actual_negative_bundle_framing_pow (T : TLCat K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (a b c k : ℕ) (ha : TLCat.Adm a b c)
    (hΔ : ∀ j ≤ a+b, JW.Δ T.δ j ≠ 0) :
    T.comp (negativeBundleTwist T A a b ^ k) (T.VgM (a+b) a b c) =
      ((ribbonScalar A c)⁻¹)^k • T.VgM (a+b) a b c := by
  induction k with
  | zero => simp only [pow_zero, T.one_def, T.id_comp, one_smul]
  | succ k ih =>
    rw [pow_succ', T.mul_def, T.comp_assoc, ih, T.comp_smul_right,
      actual_negative_bundle_framing T A hA hδ a b c ha hΔ, smul_smul]
    rw [pow_succ]

#print axioms actual_negative_bundle_framing
#print axioms actual_negative_bundle_framing_pow
end JonesRec.Skein
