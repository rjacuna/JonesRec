import JonesRec.Skein.RibbonCupBend

/-! The right-side ribbon turn required by the actual 8_11 component
circulation. Its slot range is distinct from the checked left-side bend.
These are planar cup/cap identities, with no candidate or Ann premise. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem actual_right_cap_bend_cup_stack (T : TLCat.{u} K) (r : ℕ) :
    ∀ n i : ℕ, i ≤ n →
    T.comp (T.cap (r+2*n+2) (n+2+i)) (T.cupsG r 0 (n+2)) =
      T.comp (T.cup (r+2*n) (n-i)) (T.cupsG r 0 n) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have hi0 : i=0 := by omega
    subst i
    simp only [TLCat.cupsG, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
      Nat.sub_zero, T.comp_id]
    change T.comp (T.cap (r+2) 2) (T.comp (T.cup (r+2) 1) (T.cup r 0)) = T.cup r 0
    rw [← T.comp_assoc, T.zag (r+1) 1 (by omega), T.id_comp]
  | succ n ih =>
    intro i hi
    cases i with
    | zero =>
      change T.comp (T.cap (r+2*n+4) (n+3))
        (T.comp (T.cup (r+2*n+4) (0+n+2)) (T.cupsG r 0 (n+2))) =
        T.comp (T.cup (r+2*n+2) (n+1)) (T.cupsG r 0 (n+1))
      rw [show 0+n+2=n+2 by omega, ← T.comp_assoc,
        T.zag (r+2*n+3) (n+2) (by omega), T.id_comp]
      rw [T.cupsG_succ, show 0+(n+1)=n+1 by omega]
      rfl
    | succ j =>
      have hj : j ≤ n := by omega
      rw [Nat.succ_sub_succ_eq_sub, show n+1+2+(j+1)=n+4+j by omega]
      change T.comp (T.cap (r+2*n+4) (n+4+j))
        (T.comp (T.cup (r+2*n+4) (0+n+2)) (T.cupsG r 0 (n+2))) =
        T.comp (T.cup (r+2*n+2) (n-j))
          (T.comp (T.cup (r+2*n) (0+n)) (T.cupsG r 0 n))
      rw [show 0+n+2=n+2 by omega, show 0+n=n by omega]
      have hcc := T.cap_cup (r+2*n+2) (n+2) j (by omega)
      rw [show n+2+2+j=n+4+j by omega] at hcc
      rw [← T.comp_assoc, hcc, T.comp_assoc, ih j hj, ← T.comp_assoc]
      have hcu := T.cup_cup (r+2*n) (n-j) j (by omega)
      rw [show n-j+2+j=n+2 by omega, show n-j+j=n by omega] at hcu
      rw [hcu, T.comp_assoc]

/-- Opposite-category right bend, used when the circulating coupon meets
the closing cap rather than the opening cup. -/
theorem actual_right_cup_bend_cap_stack (T : TLCat.{u} K) (r n i : ℕ) (hi : i ≤ n) :
    T.comp (T.capsG r 0 (n+2)) (T.cup (r+2*n+2) (n+2+i)) =
      T.comp (T.capsG r 0 n) (T.cap (r+2*n) (n-i)) := by
  have h := actual_right_cap_bend_cup_stack T.opCat r n i hi
  simp only [TLCat.opCat_comp, TLCat.opCat_cupsG] at h
  change T.comp (T.capsG r 0 (n+2)) (T.cup (r+2*n+2) (n+2+i)) =
    T.comp (T.capsG r 0 n) (T.cap (r+2*n) (n-i)) at h
  exact h

#print axioms actual_right_cap_bend_cup_stack
#print axioms actual_right_cup_bend_cap_stack
end JonesRec.Skein
