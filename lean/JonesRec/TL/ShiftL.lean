import JonesRec.TL.Bubble

/-!
# Left shift of a Temperley–Lieb category

`T.shiftL k hδ` adds `k` straight strands on the LEFT: its `n` strands are the `k + n` strands of `T`, its
generators are those of `T` moved past strand `k`, and its trace is `T`'s trace normalised by `δ ^ k`
(so that the empty diagram still has trace `1`; this needs `hδ : T.δ ≠ 0`).

Main results:
* `tr_one` : `T.tr n (T.id n) = T.δ ^ n`;
* `shiftL` : the shifted category;
* `shiftL_comp`, `shiftL_tr` : its composition and trace in terms of `T`;
* `shiftL_e` : its letters are the letters of `T` after strand `k`;
* `shiftL_f` : its Jones–Wenzl idempotent is the shifted idempotent `T.fsh (k + n) k m`;
* `shiftL_fsh` : its shifted idempotents are shifted idempotents of `T`.
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

section ShiftPart

theorem tr_one (n : ℕ) : T.tr n (T.id n) = T.δ ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact T.tr_zero
  | succ n ih => rw [← T.wr_id, T.tr_wr, ih, pow_succ, mul_comm]

/-- `k` straight strands on the LEFT: a Temperley–Lieb category whose `n` strands are `k + n` strands of `T`. -/
noncomputable def shiftL (k : ℕ) (hδ : T.δ ≠ 0) : TLCat.{u} K where
  Hom n m := T.Hom (k + n) (k + m)
  comp x y := T.comp x y
  id n := T.id (k + n)
  wr x := T.wr x
  cup n i := T.cup (k + n) (k + i)
  cap n i := T.cap (k + n) (k + i)
  δ := T.δ
  tr n := (T.δ ^ k)⁻¹ • T.tr (k + n)
  comp_assoc x y z := T.comp_assoc x y z
  id_comp x := T.id_comp x
  comp_id x := T.comp_id x
  comp_add_left x y z := T.comp_add_left x y z
  comp_add_right x y z := T.comp_add_right x y z
  comp_smul_left c x z := T.comp_smul_left c x z
  comp_smul_right c x z := T.comp_smul_right c x z
  wr_comp x y := T.wr_comp x y
  wr_id n := T.wr_id (k + n)
  wr_add x y := T.wr_add x y
  wr_smul c x := T.wr_smul c x
  wr_cup n i h := T.wr_cup (k + n) (k + i) (by omega)
  wr_cap n i h := T.wr_cap (k + n) (k + i) (by omega)
  loop n i h := T.loop (k + n) (k + i) (by omega)
  zig n i h := T.zig (k + n) (k + i) (by omega)
  zag n i h := T.zag (k + n) (k + i) (by omega)
  cap_cap n i j h := by
    have := T.cap_cap (k + n) (k + i) j (by omega)
    rw [show k + i + 2 + j = k + (i + 2 + j) by omega, show k + i + j = k + (i + j) by omega] at this
    exact this
  cup_cup n i j h := by
    have := T.cup_cup (k + n) (k + i) j (by omega)
    rw [show k + i + 2 + j = k + (i + 2 + j) by omega, show k + i + j = k + (i + j) by omega] at this
    exact this
  cap_cup n i j h := by
    have := T.cap_cup (k + n) (k + i) j (by omega)
    rw [show k + i + 2 + j = k + (i + 2 + j) by omega, show k + i + j = k + (i + j) by omega] at this
    exact this
  cup_cap n i j h := by
    have := T.cup_cap (k + n) (k + i) j (by omega)
    rw [show k + i + 2 + j = k + (i + 2 + j) by omega, show k + i + j = k + (i + j) by omega] at this
    exact this
  tr_comp x y := by
    show (T.δ ^ k)⁻¹ * T.tr _ (T.comp x y) = (T.δ ^ k)⁻¹ * T.tr _ (T.comp y x)
    rw [T.tr_comp]
  tr_zero := by
    show (T.δ ^ k)⁻¹ * T.tr (k + 0) (T.id (k + 0)) = 1
    rw [T.tr_one, Nat.add_zero, inv_mul_cancel₀ (pow_ne_zero _ hδ)]
  tr_wr n x := by
    show (T.δ ^ k)⁻¹ * T.tr (k + n + 1) (T.wr x) = T.δ * ((T.δ ^ k)⁻¹ * T.tr (k + n) x)
    rw [T.tr_wr]; ring
  tr_wr_e n x := by
    show (T.δ ^ k)⁻¹ * T.tr (k + n + 2) (T.comp (T.wr x) (T.comp (T.cup (k + n) (k + n)) (T.cap (k + n) (k + n))))
      = (T.δ ^ k)⁻¹ * T.tr (k + n + 1) x
    rw [T.tr_wr_e]

variable (k : ℕ) (hδ : T.δ ≠ 0)

theorem shiftL_Hom (n m : ℕ) : (T.shiftL k hδ).Hom n m = T.Hom (k + n) (k + m) := rfl
@[simp] theorem shiftL_δ : (T.shiftL k hδ).δ = T.δ := rfl
theorem shiftL_comp {n m l : ℕ} (x : (T.shiftL k hδ).Hom m l) (y : (T.shiftL k hδ).Hom n m) :
    (T.shiftL k hδ).comp x y = T.comp x y := rfl
theorem shiftL_tr (n : ℕ) (x : (T.shiftL k hδ).Hom n n) :
    (T.shiftL k hδ).tr n x = (T.δ ^ k)⁻¹ * T.tr (k + n) x := rfl

/-- The letters of the shifted algebra are the letters of `T` after strand `k` (for `i ≥ 1`). -/
theorem shiftL_e (n i : ℕ) (hi : 1 ≤ i) (hin : i < n) : (T.shiftL k hδ).e n i = T.e (k + n) (k + i) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  rw [e_succ _ n i hi (by omega)]
  show _ = T.e (k + n + 2) (k + i)
  rw [e_succ T (k + n) (k + i) (by omega) (by omega)]
  show T.comp (T.cup (k + n) (k + (i - 1))) (T.cap (k + n) (k + (i - 1))) = _
  rw [show k + (i - 1) = k + i - 1 by omega]

/-- The shifted Jones–Wenzl idempotent is `fsh`. -/
theorem shiftL_f (n m : ℕ) (hm : m ≤ n) : (T.shiftL k hδ).f n m = T.fsh (k + n) k m :=
  JW.f_congr ((T.shiftL k hδ).tl n) (T.tlShift (k + n) k) rfl m fun i hi him => by
    show (T.shiftL k hδ).e n i = T.e (k + n) (k + i)
    exact T.shiftL_e k hδ n i hi (by omega)

/-- The shifted idempotents of the shifted category are shifted idempotents of `T`. -/
theorem shiftL_fsh (n k' m : ℕ) (h : k' + m ≤ n) :
    (T.shiftL k hδ).fsh n k' m = T.fsh (k + n) (k + k') m :=
  JW.f_congr ((T.shiftL k hδ).tlShift n k') (T.tlShift (k + n) (k + k')) rfl m fun i hi him => by
    show (T.shiftL k hδ).e n (k' + i) = T.e (k + n) (k + k' + i)
    rw [T.shiftL_e k hδ n (k' + i) (by omega) (by omega), Nat.add_assoc]

end ShiftPart

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.tr_one
#print axioms JonesRec.TLC.TLCat.shiftL
#print axioms JonesRec.TLC.TLCat.shiftL_tr
#print axioms JonesRec.TLC.TLCat.shiftL_e
#print axioms JonesRec.TLC.TLCat.shiftL_f
#print axioms JonesRec.TLC.TLCat.shiftL_fsh
