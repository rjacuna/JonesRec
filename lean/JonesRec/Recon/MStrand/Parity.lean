import JonesRec.Recon.MStrand.Twist

/-!
# The writhe parity of an `m`-strand braid knot

The q-variable fact for the Markov closure of a braid on `m = k + 1` strands needs the sign twist's phase
`(−1)^{n (writhe w + k)}` (`TLCat.twist_klJonesM_eq`, `Recon/MStrand/Twist.lean`) to be `1` for knot words.  This file
proves that `writhe w + k` is even for every knot word, the `m`-strand analogue of the evenness of the writhe of a
3-braid knot word used by `Recon/QVariable.lean`, and draws the consequence for the twist.

**Headlines** (namespace `JonesRec.Recon`).
* `sign_wordPermM`: for a word with letters `±j`, `1 ≤ j ≤ k`, the sign of its permutation `wordPermM k w` is
  `(−1)^{|w|}`: every letter is a transposition of two different cables (`Equiv.Perm.sign_swap`).
* `wordPermM_isCycle`, `wordPermM_support`: for a knot word (`IsKnotWordM k w`) on `k + 1 ≥ 2` strands, the
  permutation has no fixed point and one orbit, so it is a cycle whose support is every cable.  If `σ` fixed a
  cable `y`, every power would fix it, and since `y` reaches cable `0`, `y = 0`; then every power fixes `0`, and
  cable `1` could not reach it.
* `even_writhe_add_of_knotM`: for a knot word, `Even (writhe w + k)`.  The sign of an `m`-cycle is
  `−(−1)^m = (−1)^k` (`Equiv.Perm.IsCycle.sign`), so `|w| + k` is even; and `writhe w ≡ |w| (mod 2)`, since each
  letter adds `±1` to the writhe (`even_writhe_add_length`).  For `k = 0` the only valid word is the empty one.
* `TLCat.twist_klJonesM_of_knot`: for a knot word the phase is `1`,
  `(T.twist hT).klJonesM (I * A) n k w = T.klJonesM A n k w`.

**Sources.**  Mathlib supplies `Equiv.Perm.sign`, `Equiv.Perm.sign_swap`, `Equiv.Perm.IsCycle`,
`Equiv.Perm.IsCycle.sign`, `Equiv.Perm.SameCycle` and `Equiv.Perm.support`; `wordPermM`, `letterPermM`, `Valid`,
`IsKnotWordM` are from `TL/KLJonesM.lean`, `Engine.writhe_cons` and the twist from `Recon/Twist.lean`.
-/

namespace JonesRec.Recon
open JonesRec.TLC Equiv

/-- Each letter adds `±1` to the writhe, so the writhe and the length of a word have the same parity. -/
theorem even_writhe_add_length : ∀ w : List ℤ, Even (Engine.writhe w + w.length)
  | [] => by simp [Engine.writhe]
  | l :: w => by
    have ih := even_writhe_add_length w
    rw [Engine.writhe_cons, List.length_cons, Int.even_iff] at *
    push_cast
    split_ifs <;> omega

/-- A valid letter is a transposition of two different cables: its sign is `−1`. -/
theorem sign_letterPermM (k : ℕ) (l : ℤ) (hl : 1 ≤ l.natAbs ∧ l.natAbs ≤ k) :
    Perm.sign (letterPermM k l) = -1 := by
  unfold letterPermM
  rw [dif_pos hl]
  exact Perm.sign_swap (by simp only [ne_eq, Fin.ext_iff]; omega)

/-- The sign of the permutation of a valid word is `(−1)^{|w|}`. -/
theorem sign_wordPermM (k : ℕ) : ∀ w : List ℤ, Valid k w → Perm.sign (wordPermM k w) = (-1) ^ w.length
  | [], _ => by simp [wordPermM]
  | l :: w, hv => by
    rw [wordPermM, map_mul, sign_wordPermM k w hv.tail, sign_letterPermM k l hv.head, List.length_cons]
    exact (pow_succ _ _).symm

/-- The permutation of a knot word on `k + 1 ≥ 2` strands has no fixed point. -/
theorem wordPermM_ne_self (k : ℕ) (hk : 1 ≤ k) (w : List ℤ) (hw : IsKnotWordM k w) (y : Fin (k + 1)) :
    wordPermM k w y ≠ y := by
  set σ := wordPermM k w
  have fix : ∀ x : Fin (k + 1), σ x = x → x = 0 := by
    intro x hx
    obtain ⟨t, -, ht⟩ := hw x
    rwa [Perm.pow_apply_eq_self_of_apply_eq_self hx t] at ht
  intro hy
  have h0 : σ 0 = 0 := by rw [← fix y hy]; exact hy
  obtain ⟨t, -, ht⟩ := hw ⟨1, by omega⟩
  have h1 : (σ ^ t) 0 = 0 := Perm.pow_apply_eq_self_of_apply_eq_self h0 t
  have := (σ ^ t).injective (ht.trans h1.symm)
  simp [Fin.ext_iff] at this

/-- **The permutation of a knot word is a cycle** (on `k + 1 ≥ 2` strands). -/
theorem wordPermM_isCycle (k : ℕ) (hk : 1 ≤ k) (w : List ℤ) (hw : IsKnotWordM k w) :
    (wordPermM k w).IsCycle := by
  refine ⟨0, wordPermM_ne_self k hk w hw 0, fun y _ => ?_⟩
  obtain ⟨t, -, ht⟩ := hw y
  exact Perm.SameCycle.symm (show Perm.SameCycle (wordPermM k w) y 0 from ⟨(t : ℤ), by rw [zpow_natCast]; exact ht⟩)

/-- The support of the permutation of a knot word is every cable. -/
theorem wordPermM_support (k : ℕ) (hk : 1 ≤ k) (w : List ℤ) (hw : IsKnotWordM k w) :
    (wordPermM k w).support = Finset.univ :=
  Finset.eq_univ_of_forall fun y => Perm.mem_support.2 (wordPermM_ne_self k hk w hw y)

/-- **The writhe parity of a knot word on `m = k + 1` strands**: `writhe w + k` is even.  The permutation is an
`m`-cycle, of sign `(−1)^k`; it is also a product of `|w|` transpositions, and `writhe w ≡ |w| (mod 2)`. -/
theorem even_writhe_add_of_knotM (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) :
    Even (Engine.writhe w + k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · cases w with
    | nil => simp [Engine.writhe]
    | cons l w => have := hv.head; omega
  have hs := sign_wordPermM k w hv
  rw [(wordPermM_isCycle k hk w hw).sign, wordPermM_support k hk w hw, Finset.card_univ, Fintype.card_fin] at hs
  have hz := congrArg (fun u : ℤˣ => (u : ℤ)) hs
  simp only [Units.val_neg] at hz
  erw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at hz
  simp only [Units.val_neg, Units.val_one] at hz
  rw [pow_succ, mul_neg_one, neg_neg, neg_one_pow_eq_pow_mod_two (R := ℤ) k,
    neg_one_pow_eq_pow_mod_two (R := ℤ) w.length] at hz
  have hpar : k % 2 = w.length % 2 := by
    rcases Nat.mod_two_eq_zero_or_one k with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one w.length with h2 | h2 <;> rw [h1, h2] at hz <;> omega
  have hwl := even_writhe_add_length w
  rw [Int.even_iff] at hwl ⊢
  omega

/-- **For a knot word the twist phase is `1`**: the `m`-strand Kauffman–Lins value of the sign twist at `I·A` is the
value at `A`. -/
theorem _root_.JonesRec.TLC.TLCat.twist_klJonesM_of_knot {K : Type*} [Field K] (T : TLC.TLCat K)
    (hT : TLC.TLCat.OddZero T) {I : K} (hI : I * I = -1) (A : K) (n k : ℕ) (w : List ℤ) (hv : Valid k w)
    (hw : IsKnotWordM k w) : (T.twist hT).klJonesM (I * A) n k w = T.klJonesM A n k w := by
  rw [T.twist_klJonesM_eq hT hI, ((even_writhe_add_of_knotM k w hv hw).mul_left (n : ℤ)).neg_one_zpow, one_mul]

end JonesRec.Recon

#print axioms JonesRec.Recon.sign_wordPermM
#print axioms JonesRec.Recon.wordPermM_isCycle
#print axioms JonesRec.Recon.even_writhe_add_of_knotM
#print axioms JonesRec.TLC.TLCat.twist_klJonesM_of_knot
