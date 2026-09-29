import JonesRec.TL.KLJones

/-!
# Cutting the closure open, and the augmentation

After the merge (`KnotMerge.lean`) the engine's value is the closure of `(f_n ⊗ 1 ⊗ 1) * C` on `3n` strands, `C` the
cabled braid.  This file proves, in any `TLCat`, that this closure is `c * Δ_n` whenever `c` is the augmentation of
the `(n, n)`-tangle obtained by closing the last `2n` strands of `C` (`tr_f_cable`).  These are steps 3 and 4 of the
integrality argument.

* **Partial closure.**  `pc Z = cap ∘ (Z ⊗ 1) ∘ cup` closes the last strand of `Z : End (m + 1)`, and `pcIter k`
  closes the last `k`.  Since `f_n` with `n ≤ m` does not touch the last strand, the closure of `f_n * Z` equals the
  closure of `f_n * pc Z` (`tr_f_mul_pc`, from `TLCat.tr_wr_e` and `TLCat.cap_f`), hence also after `k` closures
  (`tr_f_mul_pcIter`).  `cut n C` closes the last `2n` strands of `C : End (3n)`, and
  `tr_{3n} (f_n * C) = tr_n (f_n * cut n C)` (`tr_f_mul_cut`).
* **The TL subalgebra.**  `JW.A N` is the span of the words in `e_1, …, e_{N-1}`.  It is preserved by adding a strand
  (`wr_mem_A`) and by partial closure (`pc_mem_A`, `pcIter_mem_A`, via `TLCat.cap_A_cup_mem`), and it contains every
  `e`, every crossing `B + B⁻¹ e`, and so every block crossing and the cabled braid (`e_mem_A`, `X_mem_A`,
  `sOver_mem_A`, `Xab_mem_A`, `cable_mem_A`).  So `cut n C ∈ JW.A n` (`cut_mem_A`).
* **Augmentation.**  Every `x ∈ JW.A n` is `c • 1` plus an element of the ideal `JW.I n` spanned by the nonempty
  words (`JW.A_decomp`), and that ideal is killed by `f_n` (`JW.I_mul_f`).  So `f_n * x = c • f_n` and
  `tr_n (f_n * x) = c * Δ_n` by the closure of the projector (`TLCat.tr_f`); this is `tr_f_mul_of_decomp`.

Mathlib supplies `Submodule.span_induction` and the submodule algebra; the Temperley–Lieb facts are the project's
own TL library.  The augmentation `c` is identified with the identity coefficient in the matching model in
`MatchAug.lean`.  Headline: `tr_f_cable`; also `pc`, `pcIter`, `cut`, `tr_f_mul_cut`, `cut_mem_A`, `cable_mem_A`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat

variable {K : Type*} [Field K] (T : TLCat K)

/-- Partial closure of the last strand: `cap_{m,m} ∘ wr Z ∘ cup_{m,m}`. -/
noncomputable def pc {m : ℕ} (Z : T.End (m + 1)) : T.End m :=
  T.comp (T.cap m m) (T.comp (T.wr Z) (T.cup m m))

/-- Partial closure of the last `k` strands. -/
noncomputable def pcIter {m : ℕ} : ∀ k, T.End (m + k) → T.End m
  | 0, Z => Z
  | k + 1, Z => pcIter k (pc T Z)

/-- **Cutting one strand open**: the closure of `f_n Z` on `m + 1` strands is the closure of `f_n (pc Z)`. -/
theorem tr_f_mul_pc {m n : ℕ} (hn : n ≤ m) (Z : T.End (m + 1)) :
    T.tr (m + 1) (T.f (m + 1) n * Z) = T.tr m (T.f m n * pc T Z) := by
  rw [← T.tr_wr_e m, T.wr_mul, T.wr_f _ _ (by omega), ← T.comp_assoc, T.tr_comp, mul_def, ← T.comp_assoc,
    ← T.comp_assoc, T.cap_f m m n hn le_rfl, mul_def, pc]
  simp only [T.comp_assoc]

theorem tr_f_mul_pcIter {m n : ℕ} (hn : n ≤ m) : ∀ (k : ℕ) (Z : T.End (m + k)),
    T.tr (m + k) (T.f (m + k) n * Z) = T.tr m (T.f m n * pcIter T k Z)
  | 0, Z => rfl
  | k + 1, Z => (tr_f_mul_pc T (m := m + k) (by omega) Z).trans (tr_f_mul_pcIter hn k (pc T Z))

/-- Adding a strand keeps the algebra. -/
theorem wr_mem_A {m : ℕ} {x : T.End m} (hx : x ∈ JW.A (T.tl m) m) : T.wr x ∈ JW.A (T.tl (m + 1)) (m + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    rw [T.wr_word m l fun i hi => (hl i hi).2]
    exact Submodule.subset_span ⟨l, hl.mono (by omega), rfl⟩
  | zero => rw [T.wr_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [T.wr_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [T.wr_smul]; exact Submodule.smul_mem _ c hx

theorem pc_mem_A {m : ℕ} {Z : T.End (m + 1)} (hZ : Z ∈ JW.A (T.tl (m + 1)) (m + 1)) :
    pc T Z ∈ JW.A (T.tl m) m :=
  T.cap_A_cup_mem m m le_rfl (wr_mem_A T hZ)

theorem pcIter_mem_A {m : ℕ} : ∀ (k : ℕ) {Z : T.End (m + k)}, Z ∈ JW.A (T.tl (m + k)) (m + k) →
    pcIter T k Z ∈ JW.A (T.tl m) m
  | 0, _, hZ => hZ
  | k + 1, _, hZ => pcIter_mem_A k (pc_mem_A T hZ)

theorem e_mem_A (N i : ℕ) : T.e N i ∈ JW.A (T.tl N) N := by
  by_cases h : 1 ≤ i ∧ i < N
  · have := Submodule.subset_span (R := K) (s := JW.allWords (T.tl N) N) ⟨[i], fun j hj => by
      simp only [List.mem_singleton] at hj; subst hj; exact h, rfl⟩
    simpa [JW.word, JW.A] using this
  · have : T.e N i = 0 := by
      match N, h with
      | 0, _ => rfl
      | 1, _ => rfl
      | n + 2, h => simp only [TLCat.e]; rw [if_neg (by omega)]
    rw [this]; exact Submodule.zero_mem _

theorem X_mem_A (B : K) (N i : ℕ) : T.X B N i ∈ JW.A (T.tl N) N :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (JW.one_mem_A _ N)) (Submodule.smul_mem _ _ (e_mem_A T N i))

theorem sOver_mem_A (B : K) (N k : ℕ) : ∀ b, T.sOver B N k b ∈ JW.A (T.tl N) N
  | 0 => JW.one_mem_A _ N
  | b + 1 => JW.A_mul_A _ (X_mem_A T B N _) (sOver_mem_A B N k b)

theorem Xab_mem_A (B : K) (N k b : ℕ) : ∀ a, T.Xab B N k a b ∈ JW.A (T.tl N) N
  | 0 => JW.one_mem_A _ N
  | a + 1 => JW.A_mul_A _ (Xab_mem_A B N k b a) (sOver_mem_A T B N _ b)

/-- The cabled braid lies in the Temperley–Lieb subalgebra. -/
theorem cable_mem_A (A : K) (n : ℕ) : ∀ w, T.cable A n w ∈ JW.A (T.tl (n + n + n)) (n + n + n)
  | [] => JW.one_mem_A _ _
  | _ :: w => JW.A_mul_A _ (cable_mem_A A n w) (Xab_mem_A T _ _ _ _ _)

/-- **Augmentation.** If `x ∈ A(n)` and `x - c • 1 ∈ I(n)` then `tr_n (f_n x) = c Δ_n`. -/
theorem tr_f_mul_of_decomp (hδ : T.δ ≠ 0) (n : ℕ) (hΔ : JW.Good (T.tl n) n) {x : T.End n} {c : K}
    (hc : x - c • 1 ∈ JW.I (T.tl n) n) : T.tr n (T.f n n * x) = c * JW.Δ T.δ n := by
  have h := (JW.I_mul_f (T.tl n) (n := n) le_rfl hΔ hc).2
  rw [mul_sub, sub_eq_zero, mul_smul_comm, mul_one] at h
  rw [h, map_smul, smul_eq_mul, T.tr_f n n hδ le_rfl hΔ, Nat.sub_self, pow_zero, one_mul]

/-- The (1,1)-tangle of the cabled braid: its last `2n` strands closed. -/
noncomputable def cut (n : ℕ) (C : T.End (n + n + n)) : T.End n :=
  pcIter T (m := n) n (pcIter T (m := n + n) n C)

/-- The closure of `f_n * C` on `3n` strands is the closure of `f_n * cut n C` on `n` strands. -/
theorem tr_f_mul_cut (n : ℕ) (C : T.End (n + n + n)) :
    T.tr (n + n + n) (T.f (n + n + n) n * C) = T.tr n (T.f n n * cut T n C) :=
  (tr_f_mul_pcIter T (m := n + n) (by omega) n C).trans (tr_f_mul_pcIter T (m := n) le_rfl n _)

/-- Cutting open keeps the Temperley–Lieb subalgebra. -/
theorem cut_mem_A (n : ℕ) {C : T.End (n + n + n)} (hC : C ∈ JW.A (T.tl (n + n + n)) (n + n + n)) :
    cut T n C ∈ JW.A (T.tl n) n :=
  pcIter_mem_A T n (pcIter_mem_A T n hC)

/-- **Cut + augmentation**, for the single-projector closure of any cabled braid. -/
theorem tr_f_cable (hδ : T.δ ≠ 0) (A : K) (n : ℕ) (hΔ : JW.Good (T.tl n) n) (w : List ℤ) {c : K}
    (hc : cut T n (T.cable A n w) - c • 1 ∈ JW.I (T.tl n) n) :
    T.tr (n + n + n) (T.f (n + n + n) n * T.cable A n w) = c * JW.Δ T.δ n := by
  rw [tr_f_mul_cut, tr_f_mul_of_decomp T hδ n hΔ hc]

end JonesRec.Recon

#print axioms JonesRec.Recon.tr_f_mul_pcIter
#print axioms JonesRec.Recon.tr_f_mul_cut
#print axioms JonesRec.Recon.cable_mem_A
#print axioms JonesRec.Recon.cut_mem_A
#print axioms JonesRec.Recon.tr_f_mul_of_decomp
#print axioms JonesRec.Recon.tr_f_cable
