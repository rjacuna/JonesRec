import JonesRec.Skein.FusionCouponSlide

/-! The other crossing orientation for variable-width coupon transport.
It follows from the proved right slide and actual inverse braids, rather
than treating the mirror or dagger as a change of quantum parameter. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem actual_left_cup_stack_slide (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n k a b p m : ℕ)
    (hn : k+a+b ≤ n) (hp : p ≤ a) :
    T.comp (T.Xab A (n+2*m) k (a+2*m) b) (T.cupsG n (k+p) m) =
      T.comp (T.cupsG n (k+b+p) m) (T.Xab A n k a b) := by
  have hr := actual_right_cup_stack_slide T A⁻¹ (inv_ne_zero hA) hδ.inv
    n k b a p (by omega) hp m
  have hb : T.Xab A (n+2*m) k (a+2*m) b *
      T.Xab A⁻¹ (n+2*m) k b (a+2*m) = 1 := by
    simpa only [inv_inv] using T.Xab_inv (inv_ne_zero hA) hδ.inv
      (n+2*m) k b (a+2*m) (by omega)
  have hs := T.Xab_inv hA hδ n k a b hn
  have h := congrArg (fun z => T.comp (T.Xab A (n+2*m) k (a+2*m) b)
    (T.comp z (T.Xab A n k a b))) hr
  simp only [T.comp_assoc] at h
  rw [← T.comp_assoc (T.Xab A (n+2*m) k (a+2*m) b)
      (T.Xab A⁻¹ (n+2*m) k b (a+2*m)), ← T.mul_def, hb,
    T.one_def, T.id_comp, ← T.mul_def (T.Xab A⁻¹ n k b a), hs,
    T.one_def, T.comp_id] at h
  exact h.symm

#print axioms actual_left_cup_stack_slide
end JonesRec.Skein
