import JonesRec.Skein.FusionCouponSlide
import JonesRec.Skein.EncirclingNaturality

/-! Actual mirrored coupon rules for the downward segments of a plat
component. Reflection reverses the cable order, not its crossing sign. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem actual_dagger_block_cross (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (n k a b : ℕ) :
    D.dag (T.Xab A n k a b) = T.Xab A n k b a := by
  induction a with
  | zero => simp only [TLCat.Xab_zero, D.dag_one, T.Xab_zero_right]
  | succ a ih =>
    rw [T.Xab_succ, D.dag_mul, dagger_sOver, ih, ← T.Xab_split_right]

theorem actual_dagger_cup_stack (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (n p : ℕ) (hp : p ≤ n) (m : ℕ) :
    D.dag (T.cupsG n p m) = T.capsG n p m := by
  induction m with
  | zero => simp only [TLCat.cupsG_zero, TLCat.capsG_zero, D.dag_id]
  | succ m ih =>
    rw [T.cupsG_succ, D.dag_comp, ih, D.dag_cup _ _ (by omega), T.capsG_succ]

noncomputable def dualPaddedFusionCoupon (T : TLCat.{u} K)
    (n o p m x y c : ℕ) : T.Hom (n+2*m) n :=
  T.comp (T.fsh n o c)
    (T.comp (T.capsG n (o+p) m)
      (T.comp (T.fsh (n+2*m) (o+x) y) (T.fsh (n+2*m) o x)))

theorem actual_dagger_padded_coupon (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (n o p m x y c : ℕ) (hp : o+p ≤ n) :
    D.dag (paddedFusionCoupon T n o p m x y c) =
      dualPaddedFusionCoupon T n o p m x y c := by
  unfold paddedFusionCoupon dualPaddedFusionCoupon
  rw [D.dag_comp, D.dag_comp, D.dag_comp, D.dag_fsh, D.dag_fsh, D.dag_fsh,
    actual_dagger_cup_stack T D n (o+p) hp m]
  simp only [T.comp_assoc]

theorem actual_dual_fusion_coupon_slide (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (n k a b p m x y c : ℕ) (hn : k+a+b ≤ n)
    (hp : p ≤ b) (hxy : x+y ≤ b+2*m) (hc : c ≤ b) :
    T.comp (dualPaddedFusionCoupon T n (k+a) p m x y c)
      (T.Xab A (n+2*m) k (b+2*m) a) =
    T.comp (T.Xab A n k b a) (dualPaddedFusionCoupon T n k p m x y c) := by
  have h := congrArg (fun z => D.dag z)
    (actual_right_fusion_coupon_slide T A hA hδ n k a b p m x y c hn hp hxy hc)
  simpa only [D.dag_comp, actual_dagger_block_cross,
    actual_dagger_padded_coupon T D n (k+a) p m x y c (by omega),
    actual_dagger_padded_coupon T D n k p m x y c (by omega)] using h

#print axioms actual_dual_fusion_coupon_slide
end JonesRec.Skein
