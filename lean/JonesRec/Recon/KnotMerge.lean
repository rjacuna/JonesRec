import JonesRec.TL.KLJones

/-!
# Merging the three cable projectors of a knot word

The engine computes the coloured Jones polynomial of the closure of a 3-braid word `w` as the closure of
`Pout n n * cable A n w` on `3n` strands, where `cable A n w` is the `n`-cabled braid (`TLCat.cable`) and
`Pout n n = f_n ⊗ f_n ⊗ f_n` puts a Jones–Wenzl projector on each of the three cables.  This file proves, in any
`TLCat` (so in every model at once), that when the closure is a **knot** the three projectors can be merged into
one: the closure of `Pout n n * C` equals the closure of `(f_n ⊗ 1 ⊗ 1) * C` (`tr_Pout_knot`).  This is step 2 of
the integrality argument: with a single projector left, the last `2n` strands can be cut open (`CutOpen.lean`).

* **Knot words.**  `letterPerm l` is the transposition of cables made by one cabled letter, `wordPerm w` the
  permutation of the whole word, and `IsKnotWord w` says `wordPerm w` has no fixed point, i.e. the closure has one
  component.  It is decidable (`[1, 2, 1, 2]` is a knot word, `[1, 1, 2]` is not).  A fixed-point-free permutation
  of `Fin 3` is one of the two 3-cycles (`threeCycle`, by `decide`).
* **Transport of projectors.**  `Pc n i` is the projector `f_n` on cable `i`.  A block crossing commutes with a
  block idempotent on a disjoint block (`Xab_fsh_far`, via `JW.f_rel`), and slides a projector across the crossing
  onto the other cable (`TLCat.Xab_fsh_left` / `Xab_fsh_right`); hence one cabled letter carries `Pc n i` to
  `Pc n (letterPerm l i)` (`cross_mul_Pc`) and the cabled braid carries it to `Pc n (wordPerm w i)`
  (`cable_mul_Pc`).  The three projectors commute and are idempotent (`Pc_comm`, `Pc_idem`), and their product is
  `Pout n n` (`Pout_eq`).
* **Merge.**  If `C * P_j = P_i * C`, `Q * P_i = Q` and `P_j` commutes with `Q`, then `tr (Q * P_j * C) = tr (Q * C)`
  (`tr_merge`): move `P_j` once round the closure, through `C`, where `Q` absorbs it.  For a 3-cycle this is applied
  twice, which removes `Pc n 1` and `Pc n 2`.

Knot-ness is used only here; for a link some projector is carried to itself and cannot be absorbed.  Mathlib
supplies the permutation group `Equiv.Perm (Fin 3)` and its decision procedure; the Temperley–Lieb facts
(`JW.f_rel`, `JW.idem`, `TLCat.fsh_comm_fsh`, `TLCat.wrn_ff`, the crossing–projector slides) are the project's own
TL library.  Headline: `tr_Pout_knot`; also `wordPerm`, `IsKnotWord`, `threeCycle`, `cable_mul_Pc`, `tr_merge`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat

/-- The permutation of the three cables made by one letter (`natAbs = 2`: cables 2–3, else 1–2). -/
def letterPerm (l : ℤ) : Equiv.Perm (Fin 3) := if l.natAbs = 2 then Equiv.swap 1 2 else Equiv.swap 0 1

/-- The permutation of a word, first letter applied first: `cable (l :: w) = cable w * cross l`. -/
def wordPerm : List ℤ → Equiv.Perm (Fin 3)
  | [] => 1
  | l :: w => wordPerm w * letterPerm l

/-- The closure of the 3-braid `w` is a knot: its permutation has no fixed point (a 3-cycle). -/
def IsKnotWord (w : List ℤ) : Prop := ∀ i, wordPerm w i ≠ i

instance : DecidablePred IsKnotWord := fun w => by unfold IsKnotWord; infer_instance

example : IsKnotWord [1, 2, 1, 2] := by decide
example : ¬ IsKnotWord [1, 1, 2] := by decide

/-- A fixed-point-free permutation of `Fin 3` is one of the two 3-cycles. -/
theorem threeCycle (π : Equiv.Perm (Fin 3)) (h : ∀ i, π i ≠ i) :
    (π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0) ∨ (π 0 = 2 ∧ π 1 = 0 ∧ π 2 = 1) := by
  revert π; decide

variable {K : Type*} [Field K] (T : TLCat K)

theorem tr_mul_comm {N : ℕ} (x y : T.End N) : T.tr N (x * y) = T.tr N (y * x) := by
  rw [T.mul_def, T.mul_def, T.tr_comp]

/-- The Jones–Wenzl projector on cable `i`. -/
noncomputable def Pc (n : ℕ) (i : Fin 3) : T.End (n + n + n) := T.fsh (n + n + n) (![0, n, n + n] i) n

/-- A block crossing commutes with a block idempotent on a disjoint block. -/
theorem Xab_fsh_far {B : K} (N k a b k' c : ℕ) (h : k' + c ≤ k ∨ k + a + b ≤ k') :
    T.Xab B N k a b * T.fsh N k' c = T.fsh N k' c * T.Xab B N k a b :=
  JW.f_rel (T.tlShift N k') (T.tlShift N k') rfl (fun x y => T.Xab B N k a b * x = y * T.Xab B N k a b)
    (by simp)
    (fun x x' y y' hx hy => by
      show _ * (x * y) = (x' * y') * _
      rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc])
    (fun c x x' y y' hx hy => by
      show _ * (x - c • y) = (x' - c • y') * _
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hx, hy])
    c (fun j h1 h2 => by
      show T.Xab B N k a b * T.e N (k' + j) = T.e N (k' + j) * T.Xab B N k a b
      exact (T.e_Xab_comm N k a b (k' + j) (by omega)).symm)

/-- One cabled letter carries the projector on cable `i` to cable `letterPerm l i`. -/
theorem cross_mul_Pc (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n : ℕ) (l : ℤ) (i : Fin 3) :
    T.cross A n l * Pc T n i = Pc T n (letterPerm l i) * T.cross A n l := by
  have hB : (if 0 < l then A else A⁻¹) ≠ 0 := by split_ifs <;> simp [hA]
  have hδ : HδB T (if 0 < l then A else A⁻¹) := by split_ifs; exact hδA; exact hδA.inv
  unfold TLCat.cross Pc letterPerm
  generalize (if 0 < l then A else A⁻¹) = B at hB hδ
  by_cases h2 : l.natAbs = 2
  · simp only [h2, if_true]
    fin_cases i
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact Xab_fsh_far T _ n n n 0 n (Or.inl (by simp))
    · exact T.Xab_fsh_left hB hδ (n + n + n) n n n (by omega)
    · exact T.Xab_fsh_right hB hδ (n + n + n) n n n (by omega)
  · simp only [h2, if_false]
    fin_cases i
    · simpa using T.Xab_fsh_left hB hδ (n + n + n) 0 n n (by omega)
    · simpa using T.Xab_fsh_right hB hδ (n + n + n) 0 n n (by omega)
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact Xab_fsh_far T _ 0 n n (n + n) n (Or.inr (by simp))

/-- The cabled braid carries the projector on cable `i` to cable `wordPerm w i`. -/
theorem cable_mul_Pc (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n : ℕ) :
    ∀ (w : List ℤ) (i : Fin 3), T.cable A n w * Pc T n i = Pc T n (wordPerm w i) * T.cable A n w
  | [], i => by simp [TLCat.cable, wordPerm]
  | l :: w, i => by
    simp only [TLCat.cable, wordPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [mul_assoc, cross_mul_Pc T A hA hδA n l i, ← mul_assoc, cable_mul_Pc A hA hδA n w, mul_assoc]

theorem Pc_zero (n : ℕ) : Pc T n 0 = T.f (n + n + n) n := (T.f_eq_fsh_zero _ _).symm

/-- `Pout n n` is the product of the three cable projectors. -/
theorem Pout_eq (n : ℕ) : T.Pout n n = Pc T n 0 * Pc T n 1 * Pc T n 2 := by
  rw [TLCat.Pout, T.wrn_ff _ _ _ _ le_rfl, Pc_zero]
  rfl

theorem Pc_comm (n : ℕ) (i j : Fin 3) : Pc T n i * Pc T n j = Pc T n j * Pc T n i := by
  unfold Pc
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    first
    | rfl
    | exact T.fsh_comm_fsh _ _ _ _ _ (by omega) (by omega)
    | exact (T.fsh_comm_fsh _ _ _ _ _ (by omega) (by omega)).symm

theorem Pc_idem (n : ℕ) (hΔ : ∀ k < n, JW.Δ T.δ k ≠ 0) (i : Fin 3) : Pc T n i * Pc T n i = Pc T n i := by
  unfold Pc
  refine JW.idem (T.tlShift (n + n + n) _) n ?_ (fun k hk => hΔ k hk)
  show n ≤ n + n + n - _
  fin_cases i <;> simp

/-- The merge step: moving `P_j` round the closure onto `P_i = P_{π j}`, which `Q` absorbs. -/
theorem tr_merge {N : ℕ} (Q Pi Pj C : T.End N) (hC : C * Pj = Pi * C) (hQ : Q * Pi = Q)
    (hc : Pj * Q = Q * Pj) : T.tr N (Q * Pj * C) = T.tr N (Q * C) :=
  calc T.tr N (Q * Pj * C) = T.tr N (C * (Q * Pj)) := tr_mul_comm T _ _
    _ = T.tr N (C * Pj * Q) := by rw [← hc, mul_assoc]
    _ = T.tr N (Pi * (C * Q)) := by rw [hC, mul_assoc]
    _ = T.tr N (C * (Q * Pi)) := by rw [tr_mul_comm T, mul_assoc]
    _ = T.tr N (Q * C) := by rw [hQ, tr_mul_comm T]

/-- **Merge.** For a knot word the three projectors reduce to one. -/
theorem tr_Pout_knot (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n : ℕ)
    (hΔ : ∀ k < n, JW.Δ T.δ k ≠ 0) (w : List ℤ) (hw : IsKnotWord w) :
    T.tr (n + n + n) (T.Pout n n * T.cable A n w) = T.tr (n + n + n) (T.f (n + n + n) n * T.cable A n w) := by
  have hC := cable_mul_Pc T A hA hδA n w
  have hI := Pc_idem T n hΔ
  have hc := Pc_comm T n
  set C := T.cable A n w
  rw [Pout_eq, ← Pc_zero]
  rcases threeCycle _ hw with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [tr_merge T _ (Pc T n 0) _ C (by rw [hC, h2]) (by rw [mul_assoc, hc 1 0, ← mul_assoc, hI])
        (by rw [← mul_assoc, ← hc, mul_assoc, hc 2 1, mul_assoc]),
      hc 0 1, tr_merge T _ (Pc T n 1) _ C (by rw [hC, h0]) (hI 1) (hc 0 1),
      ← h0, ← hC, tr_mul_comm T]
  · rw [mul_assoc (Pc T n 0), hc 1 2, ← mul_assoc (Pc T n 0),
      tr_merge T _ (Pc T n 0) _ C (by rw [hC, h1]) (by rw [mul_assoc, hc 2 0, ← mul_assoc, hI])
        (by rw [← mul_assoc, ← hc, mul_assoc, hc 1 2, mul_assoc]),
      hc 0 2, tr_merge T _ (Pc T n 2) _ C (by rw [hC, h0]) (hI 2) (hc 0 2),
      ← h0, ← hC, tr_mul_comm T]

end JonesRec.Recon

#print axioms JonesRec.Recon.threeCycle
#print axioms JonesRec.Recon.Xab_fsh_far
#print axioms JonesRec.Recon.cable_mul_Pc
#print axioms JonesRec.Recon.Pout_eq
#print axioms JonesRec.Recon.tr_merge
#print axioms JonesRec.Recon.tr_Pout_knot
