import JonesRec.Skein.FusionCouponSlide

/-! Bind the slid coupon to the existing actual vertex and left-shifted
PV definitions. These are casts of concrete diagrams, not seam premises. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem paddedFusionCoupon_V (T : TLCat.{u} K) (m n p : ℕ) :
    paddedFusionCoupon T (n+p) 0 p m (p+m) (n+m) (n+p) = T.V m n p := by
  rw [paddedFusionCoupon_eq_PV, ← T.V_eq_PV]

/-- The local right-side coupon is exactly the established left-shifted
PV, after the necessary associativity cast on the output strand count. -/
theorem paddedFusionCoupon_shiftL_PV (T : TLCat.{u} K) (hδ0 : T.δ ≠ 0)
    (k C p m a b c : ℕ) (hc : c ≤ C) (hab : a+b ≤ C+2*m) :
    paddedFusionCoupon T (k+C) k p m a b c =
      T.comp (T.eqH (by omega : k+(C+2*m) = k+C+2*m))
        ((T.shiftL k hδ0).PV C p m a b c) := by
  rw [T.shiftL_PV hδ0 k C p m a b c hc hab]
  unfold paddedFusionCoupon
  rw [← T.comp_assoc (T.eqH (by omega : k+(C+2*m) = k+C+2*m)),
    T.eqH_comp_eqH, T.eqH_self, T.id_comp]

#print axioms paddedFusionCoupon_V
#print axioms paddedFusionCoupon_shiftL_PV
end JonesRec.Skein
