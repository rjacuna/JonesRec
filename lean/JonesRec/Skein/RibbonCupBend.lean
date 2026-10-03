import JonesRec.TL.TetLemma2s
import Mathlib.Tactic

/-! Actual cup/cap bending across an entire cabled ribbon cup. The slot
is reflected (i becomes n-i); dagger alone does not supply this rotation. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem actual_cap_bend_nested_cup (T : TLCat.{u} K) :
    ∀ n i : ℕ, i ≤ n →
    T.comp (T.cap (0+2*n+2) i) (T.cupsG 0 0 (n+2)) =
      T.comp (T.cup (0+2*n) (0+2*n-i)) (T.cupsG 0 0 n) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have hi0 : i=0 := by omega
    subst i
    simp only [TLCat.cupsG, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.sub_zero, T.comp_id]
    change T.comp (T.cap 2 0) (T.comp (T.cup 2 1) (T.cup 0 0)) = T.cup 0 0
    rw [← T.comp_assoc, T.zig 1 0 (by omega), T.id_comp]
  | succ n ih =>
    intro i hi
    by_cases hin : i ≤ n
    · change T.comp (T.cap (0+2*n+4) i)
        (T.comp (T.cup (0+2*n+4) (0+n+2)) (T.cupsG 0 0 (n+2))) =
        T.comp (T.cup (0+2*n+2) (0+2*n+2-i))
          (T.comp (T.cup (0+2*n) (0+n)) (T.cupsG 0 0 n))
      rw [show 0+n+2=n+2 by omega, show 0+n=n by omega]
      have hcc := T.cup_cap (0+2*n+2) i (n-i) (by omega)
      rw [show i+2+(n-i)=n+2 by omega, show i+(n-i)=n by omega] at hcc
      rw [← T.comp_assoc, hcc, T.comp_assoc, ih i hin, ← T.comp_assoc]
      have hcu := T.cup_cup (0+2*n) n (n-i) (by omega)
      rw [show n+2+(n-i)=0+2*n+2-i by omega,
        show n+(n-i)=0+2*n-i by omega] at hcu
      rw [← hcu]
      rw [T.comp_assoc]
    · have hii : i=n+1 := by omega
      subst i
      change T.comp (T.cap (0+2*n+4) (n+1))
        (T.comp (T.cup (0+2*n+4) (0+n+2)) (T.cupsG 0 0 (n+2))) =
        T.comp (T.cup (0+2*n+2) (0+2*n+2-(n+1))) (T.cupsG 0 0 (n+1))
      rw [show 0+n+2=n+2 by omega]
      have hz := T.zig (0+2*n+3) (n+1) (by omega)
      rw [← T.comp_assoc, hz, T.id_comp,
        show 0+2*n+2-(n+1)=n+1 by omega]
      rw [T.cupsG_succ, show 0+(n+1)=n+1 by omega]
      rfl

/-- The opposite-category bend handles the other oriented ribbon turn. -/
theorem actual_cup_bend_nested_cap (T : TLCat.{u} K) (n i : ℕ) (hi : i ≤ n) :
    T.comp (T.capsG 0 0 (n+2)) (T.cup (0+2*n+2) i) =
      T.comp (T.capsG 0 0 n) (T.cap (0+2*n) (0+2*n-i)) := by
  have h := actual_cap_bend_nested_cup T.opCat n i hi
  simp only [TLCat.opCat_comp, TLCat.opCat_cupsG] at h
  change T.comp (T.capsG 0 0 (n+2)) (T.cup (0+2*n+2) i) =
    T.comp (T.capsG 0 0 n) (T.cap (0+2*n) (0+2*n-i)) at h
  exact h


#print axioms actual_cup_bend_nested_cap
#print axioms actual_cap_bend_nested_cup
end JonesRec.Skein
