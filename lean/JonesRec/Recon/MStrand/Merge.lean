import JonesRec.TL.KLJonesM
import JonesRec.Recon.KnotMerge

/-!
# Merging the cable projectors of an `m`-strand knot word

`Recon/KnotMerge.lean` proves that for a 3-strand knot word the three cable projectors of the Kauffman–Lins closure
merge into one (`tr_Pout_knot`), by a case split over the two 3-cycles of `Fin 3`.  This file proves the same for a
braid on `m = k + 1` strands, for every `k`, in any `TLCat`: when the Markov closure is a knot, the closure of
`PoutM n k * cableM A n k w` equals the closure of `(f_n ⊗ 1 ⊗ ⋯ ⊗ 1) * cableM A n k w` (`tr_PoutM_knot`).  There
is no case split: the argument follows each cable round the closure along the word's permutation.

* **Transport of projectors.**  One cabled letter carries `PcM n k i` to `PcM n k (letterPermM k l i)`
  (`cross_mul_PcM`: the slides `Xab_fsh_left` / `Xab_fsh_right` onto the other cable, and `Xab_fsh_far` for a
  disjoint cable), so the cabled braid carries it to `PcM n k (wordPermM k w i)` (`cable_mul_PcM`).  The cable
  projectors commute (`PcM_comm`) and are idempotent (`PcM_idem`, which needs `Δ_j ≠ 0` for `j < n`).
* **Move.**  If `C * P_j = P_i * C` and `P_j` commutes with `Q`, then `tr (Q * P_j * C) = tr (Q * P_i * C)`
  (`tr_move`): move `P_j` once round the closure, through `C`.  Iterating it `t` times moves the projector on
  cable `j` to cable `π^t j`, `π = wordPermM k w`.
* **Merge.**  If every cable reaches cable `0` (`IsKnotWordM k w`), the projectors on any list of cables are
  absorbed into the one on cable `0` (`tr_merge_list`, by induction on the list).  Applied to all `k + 1` cables
  this is `tr_PoutM_knot`.
* **Three strands.**  On valid 3-strand words `wordPermM 2 w = wordPerm w` (`wordPermM_eq_two`), and a
  fixed-point-free permutation of `Fin 3` reaches `0` from every point in fewer than three steps, so a 3-strand
  knot word is an `m`-strand knot word at `k = 2` (`wordPermM_two`).

Knot-ness is used only here.  Mathlib supplies `Equiv.Perm (Fin (k + 1))`, its powers and the decision procedure
behind `wordPermM_two`; the Temperley–Lieb facts (`JW.idem`, `TLCat.fsh_comm_fsh`, the crossing–projector slides,
`Xab_fsh_far`, `tr_mul_comm`) are the project's own.  Headline: `tr_PoutM_knot`; also `cable_mul_PcM`,
`tr_merge_list`, `wordPermM_two`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat

variable {K : Type*} [Field K] (T : TLCat K)

/-- One cabled letter carries the projector on cable `i` to cable `letterPermM k l i`. -/
theorem cross_mul_PcM (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n k : ℕ) (l : ℤ)
    (hl : 1 ≤ l.natAbs ∧ l.natAbs ≤ k) (i : Fin (k + 1)) :
    T.crossM A n k l * T.PcM n k i = T.PcM n k (letterPermM k l i) * T.crossM A n k l := by
  have hB : (if 0 < l then A else A⁻¹) ≠ 0 := by split_ifs <;> simp [hA]
  have hδ : HδB T (if 0 < l then A else A⁻¹) := by split_ifs; exact hδA; exact hδA.inv
  unfold crossM PcM letterPermM
  rw [dif_pos hl]
  generalize (if 0 < l then A else A⁻¹) = B at hB hδ
  obtain ⟨j, hj⟩ : ∃ j, l.natAbs = j + 1 := ⟨l.natAbs - 1, by omega⟩
  have hN := NS_eq n k
  simp only [hj, Nat.add_sub_cancel] at hl ⊢
  have hfit : n * j + n + n ≤ NS n k := by rw [hN]; nlinarith
  obtain ⟨i, hi⟩ := i
  by_cases h1 : i = j
  · subst h1
    rw [Equiv.swap_apply_left]
    have := T.Xab_fsh_left hB hδ (NS n k) (n * i) n n hfit
    simpa [Nat.mul_succ] using this
  by_cases h2 : i = j + 1
  · subst h2
    rw [Equiv.swap_apply_right]
    have := T.Xab_fsh_right hB hδ (NS n k) (n * j) n n hfit
    simpa [Nat.mul_succ] using this
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
    refine Xab_fsh_far T _ (n * j) n n (n * i) n ?_
    rcases Nat.lt_or_gt_of_ne h1 with h | h
    · left; have : n * (i + 1) ≤ n * j := Nat.mul_le_mul_left n (by omega)
      simpa [Nat.mul_succ] using this
    · right; have : n * (j + 2) ≤ n * i := Nat.mul_le_mul_left n (by omega)
      simp only [Nat.mul_succ] at this; simpa using (show n * j + n + n ≤ n * i by omega)

/-- The cabled braid carries the projector on cable `i` to cable `wordPermM k w i`. -/
theorem cable_mul_PcM (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n k : ℕ) :
    ∀ (w : List ℤ), Valid k w → ∀ i : Fin (k + 1),
      T.cableM A n k w * T.PcM n k i = T.PcM n k (wordPermM k w i) * T.cableM A n k w
  | [], _, i => by simp [cableM, wordPermM]
  | l :: w, hw, i => by
    simp only [cableM, wordPermM, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [mul_assoc, cross_mul_PcM T A hA hδA n k l hw.head i, ← mul_assoc,
      cable_mul_PcM A hA hδA n k w hw.tail, mul_assoc]

theorem PcM_comm (n k : ℕ) (i j : Fin (k + 1)) : T.PcM n k i * T.PcM n k j = T.PcM n k j * T.PcM n k i := by
  have hN := NS_eq n k
  obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
  unfold PcM; simp only
  rcases lt_trichotomy i j with h | rfl | h
  · have : n * (i + 1) ≤ n * j := Nat.mul_le_mul_left n h
    have h2 : n * (j + 1) ≤ n * (k + 1) := Nat.mul_le_mul_left n (by omega)
    exact T.fsh_comm_fsh _ _ _ _ _ (by rw [Nat.mul_succ] at this; omega) (by rw [hN]; rw [Nat.mul_succ] at h2; omega)
  · rfl
  · have : n * (j + 1) ≤ n * i := Nat.mul_le_mul_left n h
    have h2 : n * (i + 1) ≤ n * (k + 1) := Nat.mul_le_mul_left n (by omega)
    exact (T.fsh_comm_fsh _ _ _ _ _ (by rw [Nat.mul_succ] at this; omega)
      (by rw [hN]; rw [Nat.mul_succ] at h2; omega)).symm

theorem PcM_idem (n k : ℕ) (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0) (i : Fin (k + 1)) :
    T.PcM n k i * T.PcM n k i = T.PcM n k i := by
  unfold PcM
  refine JW.idem (T.tlShift (NS n k) _) n ?_ (fun j hj => hΔ j hj)
  show n ≤ NS n k - n * i
  have : n * (i + 1) ≤ n * (k + 1) := Nat.mul_le_mul_left n (by omega)
  rw [NS_eq]; rw [Nat.mul_succ] at this; omega

/-- **Move.** A projector commuting with `Q` moves round the closure along the braid's permutation. -/
theorem tr_move {N : ℕ} (Q Pj Pi C : T.End N) (hC : C * Pj = Pi * C) (hc : Pj * Q = Q * Pj) :
    T.tr N (Q * Pj * C) = T.tr N (Q * Pi * C) :=
  calc T.tr N (Q * Pj * C) = T.tr N (C * (Q * Pj)) := tr_mul_comm T _ _
    _ = T.tr N (Pi * (C * Q)) := by rw [← hc, ← mul_assoc, hC, mul_assoc]
    _ = T.tr N (Q * Pi * C) := by rw [tr_mul_comm T, mul_assoc, tr_mul_comm T, mul_assoc]

theorem prodPcM_cons (n k : ℕ) (i : Fin (k + 1)) (L : List (Fin (k + 1))) :
    T.prodPcM n k (i :: L) = T.PcM n k i * T.prodPcM n k L := by
  simp [prodPcM]

theorem PcM_comm_prodPcM (n k : ℕ) (j : Fin (k + 1)) :
    ∀ L, T.PcM n k j * T.prodPcM n k L = T.prodPcM n k L * T.PcM n k j
  | [] => by simp [prodPcM]
  | i :: L => by
    rw [prodPcM_cons, ← mul_assoc, PcM_comm T n k j i, mul_assoc, PcM_comm_prodPcM n k j L, mul_assoc]

/-- **Merge, `m` cables.**  If every cable reaches cable `0` under the word's permutation, the projectors on any
list of cables are absorbed into the one on cable `0`. -/
theorem tr_merge_list (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n k : ℕ) (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0)
    (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) : ∀ L : List (Fin (k + 1)),
    T.tr (NS n k) (T.PcM n k 0 * T.prodPcM n k L * T.cableM A n k w) =
      T.tr (NS n k) (T.PcM n k 0 * T.cableM A n k w)
  | [] => by simp [prodPcM]
  | j :: L => by
    set C := T.cableM A n k w
    set π := wordPermM k w
    set Q := T.PcM n k 0 * T.prodPcM n k L
    have hQ : T.PcM n k 0 * T.prodPcM n k (j :: L) = Q * T.PcM n k j := by
      simp only [Q]
      rw [prodPcM_cons, PcM_comm_prodPcM T n k j L, mul_assoc]
    have hcQ : ∀ i, T.PcM n k i * Q = Q * T.PcM n k i := fun i => by
      simp only [Q]; rw [← mul_assoc, PcM_comm T n k i 0, mul_assoc, PcM_comm_prodPcM T n k i L, mul_assoc]
    have hmove : ∀ t (i : Fin (k + 1)), T.tr (NS n k) (Q * T.PcM n k i * C) =
        T.tr (NS n k) (Q * T.PcM n k ((π ^ t) i) * C) := by
      intro t
      induction t with
      | zero => intro i; rfl
      | succ t ih =>
        intro i
        rw [ih, tr_move T Q _ (T.PcM n k (π ((π ^ t) i))) C
          (cable_mul_PcM T A hA hδA n k w hv _) (hcQ _), pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
    obtain ⟨t, -, ht⟩ := hw j
    have habs : Q * T.PcM n k 0 = Q := by
      simp only [Q]; rw [mul_assoc, ← PcM_comm_prodPcM T n k 0 L, ← mul_assoc, PcM_idem T n k hΔ]
    rw [hQ, hmove t j, ht, habs]
    exact tr_merge_list A hA hδA n k hΔ w hv hw L

theorem PoutM_eq (n k : ℕ) (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0) :
    T.PoutM n k = T.PcM n k 0 * T.PoutM n k := by
  unfold PoutM
  rw [List.finRange_succ, prodPcM, List.map_cons, List.prod_cons, ← mul_assoc, PcM_idem T n k hΔ]

/-- **Merge headline.** For an `m`-strand knot word the `m` cable projectors reduce to the one on cable `0`, which
is `f_n` on the first `n` strands. -/
theorem tr_PoutM_knot (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n k : ℕ) (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0)
    (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) :
    T.tr (NS n k) (T.PoutM n k * T.cableM A n k w) = T.tr (NS n k) (T.f (NS n k) n * T.cableM A n k w) := by
  rw [PoutM_eq T n k hΔ, PoutM, tr_merge_list T A hA hδA n k hΔ w hv hw, PcM, Fin.val_zero, Nat.mul_zero,
    ← T.f_eq_fsh_zero]

/-! ### Three strands -/

theorem wordPermM_eq_two : ∀ w, Valid 2 w → wordPermM 2 w = wordPerm w
  | [], _ => rfl
  | l :: w, hv => by
    simp only [wordPermM, wordPerm]
    rw [wordPermM_eq_two w hv.tail]
    congr 1
    have := hv.head
    unfold letterPermM letterPerm
    rw [dif_pos this]
    rcases (show l.natAbs = 1 ∨ l.natAbs = 2 by omega) with h | h <;> simp [h]

/-- A 3-strand knot word (letters `±1, ±2`) is an `m`-strand knot word at `m = 3`. -/
theorem wordPermM_two (w : List ℤ) (hv : Valid 2 w) (hw : IsKnotWord w) : IsKnotWordM 2 w := by
  have key : ∀ π : Equiv.Perm (Fin 3), (∀ i, π i ≠ i) → ∀ i : Fin 3, ∃ t, t < 3 ∧ (π ^ t) i = 0 := by decide
  exact key _ (by rw [wordPermM_eq_two w hv]; exact hw)

end JonesRec.Recon

#print axioms JonesRec.Recon.cable_mul_PcM
#print axioms JonesRec.Recon.tr_merge_list
#print axioms JonesRec.Recon.tr_PoutM_knot
#print axioms JonesRec.Recon.wordPermM_two
