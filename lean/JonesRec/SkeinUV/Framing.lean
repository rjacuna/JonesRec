import JonesRec.SkeinUV.Twist

/-! Exact framing scalar bookkeeping. Runtime moment weights carry
(-A^3)^framing and final columns carry (-t^3)^(-surface_writhe-slope).
These lemmas justify combination after A->t has been established; they do not
infer the geometric writhe or the correctness of a mirror selection.
-/
namespace JonesRec.SkeinUV.Framing
variable {K : Type*} [Field K]

noncomputable def factor (A : Kˣ) (w : ℤ) : K := (-((A : K)^3))^w

theorem factor_add (A : Kˣ) (v w : ℤ) : factor A (v+w) = factor A v * factor A w := by
  exact zpow_add₀ (neg_ne_zero.mpr (pow_ne_zero 3 (Units.ne_zero A))) v w

theorem factor_ne_zero (A : Kˣ) (w : ℤ) : factor A w ≠ 0 :=
  zpow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero 3 (Units.ne_zero A)))

theorem factor_cancel (A : Kˣ) (w : ℤ) : factor A w * factor A (-w) = 1 := by
  rw [← factor_add]
  simp [factor]

theorem combined_correction (A : Kˣ) (framing surfaceWrithe slope : ℤ) :
    factor A framing * factor A (-surfaceWrithe-slope) =
      factor A (framing-surfaceWrithe-slope) := by
  rw [← factor_add]
  congr 1
  ring

/-- Replacing A by A^-1 reverses the scalar exponent. This is the scalar part
only; the selected reflected diagram and action need their own transport. -/
theorem mirror_factor (A : Kˣ) (w : ℤ) : factor A⁻¹ w = factor A (-w) := by
  unfold factor
  rw [zpow_neg, ← inv_zpow]
  congr 1
  simp [inv_pow, inv_neg]

end JonesRec.SkeinUV.Framing
#print axioms JonesRec.SkeinUV.Framing.combined_correction
#print axioms JonesRec.SkeinUV.Framing.mirror_factor
