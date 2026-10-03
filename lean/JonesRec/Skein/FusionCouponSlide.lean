import JonesRec.TL.CupSlide
import JonesRec.TL.Fusion

/-! Variable-width braiding slides for actual cups and fusion boxes.
These are local diagram proofs toward coupon circulation around a knot,
not an assumption of peripheral transport or annihilation. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

/-- A projector anywhere inside the right cable is transported to the
same position inside the left output cable, for every projector color. -/
theorem actual_right_subbox_slide (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n k a b s c : ℕ) (hn : k+a+b ≤ n) (hc : s+c ≤ b) :
    T.Xab A n k a b * T.fsh n (k+a+s) c =
      T.fsh n (k+s) c * T.Xab A n k a b := by
  apply JW.f_rel (T.tlShift n (k+a+s)) (T.tlShift n (k+s)) rfl
    (fun x y => T.Xab A n k a b * x = y * T.Xab A n k a b) (by simp)
    (fun x x' y y' hx hy => by
      show _ * (x*y) = (x'*y') * _
      rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc])
    (fun r x x' y y' hx hy => by
      show _ * (x-r • y) = (x'-r • y') * _
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hx, hy])
  intro j h1 h2
  change T.Xab A n k a b * T.e n (k+a+s+j) =
    T.e n (k+s+j) * T.Xab A n k a b
  have h := T.Xab_e_right hA hδ n k a b (s+j) (by omega) (by omega) hn
  simpa only [Nat.add_assoc] using h

/-- A nested stack inserted at any internal position of the right cable
slides across the actual block braid, preserving its blackboard framing. -/
theorem actual_right_cup_stack_slide (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n k a b p : ℕ) (hn : k+a+b ≤ n) (hp : p ≤ b) :
    ∀ m : ℕ,
    T.comp (T.Xab A (n+2*m) k a (b+2*m)) (T.cupsG n (k+a+p) m) =
      T.comp (T.cupsG n (k+p) m) (T.Xab A n k a b) := by
  intro m
  induction m with
  | zero => simp only [Nat.mul_zero, Nat.add_zero, TLCat.cupsG_zero, T.comp_id, T.id_comp]
  | succ m ih =>
    change T.comp (T.Xab A (n+2*m+2) k a (b+2*m+2))
      (T.comp (T.cup (n+2*m) (k+a+p+m)) (T.cupsG n (k+a+p) m)) =
      T.comp (T.comp (T.cup (n+2*m) (k+p+m)) (T.cupsG n (k+p) m))
        (T.Xab A n k a b)
    have h : T.comp (T.Xab A (n+2*m+2) k a (b+2*m+2))
        (T.cup (n+2*m) (k+a+p+m)) =
        T.comp (T.cup (n+2*m) (k+p+m)) (T.Xab A (n+2*m) k a (b+2*m)) := by
      simpa only [Nat.add_assoc] using
        T.Xab_cup hA hδ (n+2*m) k a (b+2*m) (p+m) (by omega) (by omega)
    rw [← T.comp_assoc, h, T.comp_assoc, ih, ← T.comp_assoc]

/-- The actual padded fusion coupon, with arbitrary box offset. -/
noncomputable def paddedFusionCoupon (T : TLCat.{u} K)
    (n o p m x y c : ℕ) : T.Hom n (n+2*m) :=
  T.comp (T.fsh (n+2*m) o x)
    (T.comp (T.fsh (n+2*m) (o+x) y)
      (T.comp (T.cupsG n (o+p) m) (T.fsh n o c)))

/-- This is exactly the existing actual PV diagram at zero offset. -/
theorem paddedFusionCoupon_eq_PV (T : TLCat.{u} K) (n p m x y c : ℕ) :
    paddedFusionCoupon T n 0 p m x y c = T.PV n p m x y c := by
  unfold paddedFusionCoupon TLCat.PV TLCat.ff
  simp only [Nat.zero_add, ← T.f_eq_fsh_zero, T.mul_def, T.comp_assoc]

/-- Variable-width braiding naturality of the genuine fusion coupon.
Every box and every nested cup is transported by its proved local rule. -/
theorem actual_right_fusion_coupon_slide (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n k a b p m x y c : ℕ)
    (hn : k+a+b ≤ n) (hp : p ≤ b) (hxy : x+y ≤ b+2*m) (hc : c ≤ b) :
    T.comp (T.Xab A (n+2*m) k a (b+2*m))
      (paddedFusionCoupon T n (k+a) p m x y c) =
    T.comp (paddedFusionCoupon T n k p m x y c) (T.Xab A n k a b) := by
  let C := T.Xab A (n+2*m) k a (b+2*m)
  let D := T.Xab A n k a b
  have hx : T.comp C (T.fsh (n+2*m) (k+a) x) =
      T.comp (T.fsh (n+2*m) k x) C := by
    rw [← T.mul_def, ← T.mul_def]
    simpa only [Nat.add_zero] using actual_right_subbox_slide T A hA hδ
      (n+2*m) k a (b+2*m) 0 x (by omega) (by omega)
  have hy : T.comp C (T.fsh (n+2*m) (k+a+x) y) =
      T.comp (T.fsh (n+2*m) (k+x) y) C := by
    rw [← T.mul_def, ← T.mul_def]
    exact actual_right_subbox_slide T A hA hδ (n+2*m) k a (b+2*m) x y (by omega) hxy
  have hi : T.comp D (T.fsh n (k+a) c) = T.comp (T.fsh n k c) D := by
    rw [← T.mul_def, ← T.mul_def]
    simpa only [Nat.add_zero] using actual_right_subbox_slide T A hA hδ n k a b 0 c hn (by omega)
  have hcu : T.comp C (T.cupsG n (k+a+p) m) = T.comp (T.cupsG n (k+p) m) D :=
    actual_right_cup_stack_slide T A hA hδ n k a b p hn hp m
  change T.comp C _ = T.comp _ D
  unfold paddedFusionCoupon
  rw [← T.comp_assoc C, hx, T.comp_assoc, ← T.comp_assoc C, hy,
    T.comp_assoc, ← T.comp_assoc C, hcu, T.comp_assoc, hi]
  simp only [T.comp_assoc]

#print axioms actual_right_fusion_coupon_slide
#print axioms actual_right_subbox_slide
#print axioms actual_right_cup_stack_slide
end JonesRec.Skein
