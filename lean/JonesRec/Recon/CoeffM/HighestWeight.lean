import JonesRec.Recon.CoeffM.Cable
import JonesRec.Recon.MStrand.Integrality
import JonesRec.TL.KLJonesP

/-!
# The highest-weight trace formula for a braid on `m` strands, in the tensor model

A step of the linear coefficient bound for a braid on `m = k + 1` strands.  `Coeff/HighestWeight.lean` writes the
coloured Jones value of a 3-braid word as a sum of `(n + 1)²` coordinates of the cabled braid applied to the
q-symmetric vectors `u_j`.  This file does the same for `k + 1` cables, with `(n + 1)^k` coordinates:

`klJonesM A n k w = ((-1)^n A^{n²+2n})^{-writhe w} · Σ_{J : Fin k → Fin (n+1)} Π_p w(0^{n-J p}1^{J p}) ·
  (cable (u₀ ⊗ u_{J 0} ⊗ ⋯ ⊗ u_{J (k-1)}))(0ⁿ, 0^{n-J 0}1^{J 0}, …)`

in `tensorCat A hA` (`klJonesM_tensor_eq_hw`, with the sum `hwTraceM`), for every valid word (knot or link) at every
`A` with `[j] ≠ 0` for `1 ≤ j ≤ n + 2`.  Here `w` is the pivotal weight of the tensor model's closure (`Tensor.w`),
of modulus `1` at `|A| = 1` (`Coeff.norm_w_eq_one`, `Coeff.norm_frame_eq_one`).

The chain is the 3-strand one with the three cables replaced by `k + 1`:
* **Moving the projectors** (`tr_PoutM_eq_of_decomp`, any `TLCat`).  `PoutM = f ⊗ Prest` with `Prest` the
  projectors on cables `1, …, k` (`PrestM`, `PoutM_eq_PcM_zero_mul`); by cyclicity
  `tr (PoutM · C) = tr (f · C · Prest)`, the last `k` cables are closed off (`tr_f_mul_cutM`) and the augmentation
  of the resulting `(n, n)`-tangle gives `Δ_n` (`tr_f_mul_of_decomp`).
* **Highest weight** (`Coeff.aug_eq_apply`): the augmentation is the `(0…0, 0…0)` entry.
* **Partial trace** (`cutM_val`): closing cables `1, …, k` is the partial trace over them weighted by `w`
  (`Coeff.pcIter_val`, once per cable; `glue_succ` peels the last cable).
* **Trace over the image of `Prest`** (`cut_Prest_eq`).  A column of `Prest` through `0…0` on cable `0` is
  `Σ_J (u₀ ⊗ u_J) · Prest(lead, ·)` (`Prest_col`: the image of `Prest` is q-symmetric on cables `1, …, k`,
  `symOn_PrestM`, so `eq_sum_of_symSlots` applies, and `Prest` does not touch cable `0`, `loc0_PrestM`); the weights
  move across `Prest` by the intertwining `w(H) P(H, G) = P(H, G) w(G)` (`Tensor.inter_of_mem`); and `Prest` fixes
  `C (u₀ ⊗ u_J)`, because `C` keeps q-symmetry on every cable (`PrestM_mulVec_of_symM`, `CoeffM.symM_cableM`).

No knot hypothesis is used here.  **Three strands** (`hwTraceM_two`): at `k = 2` the sum is the 3-strand
`hwTrace`, since `glue` on three cables is `cat3` (`glue_three`) and `tensM` is `tens3` (`tensM_three`).

**The integral polynomial.**  `jonesPolyM_eval_hw_of_model` turns the formula into one for `jonesPolyM`
(`klJonesM_eq_eval`, a knot word), under the hypothesis that `klJonesM` has the same value in the tensor model as in
the matching model `matchCat δ`.  That model independence holds wherever `[1], …, [2(k + 1)n + 2] ≠ 0`
(`klJonesM_tensor_eq_match`): the plat engine on the nested plat of the word computes `klJonesM` in both models
(`jonesM_eq_klJonesM_tensor`, `jonesM_eq_klJonesM_match` of `TL/KLJonesP.lean`), as the 3-strand engine does for
3-braids (`jones_eq_klJones_tensor`, `jones_eq_klJones_match`).  Hence the unconditional **`jonesPolyM_eval_hw`** and
**`jonesPolyM_eval_hw_complex`**, the `m`-strand `jonesPoly_eval_hw(_complex)`, at that genericity (in place of the
3-strand order `30n + 8`).

Mathlib supplies the matrix algebra, `Fin.cons`, `Fin.snoc`, `Fin.append` and the big operators; the Temperley–Lieb
facts are the project's own (`MStrand/Merge.lean`, `MStrand/Cut.lean`, `CutOpen.lean`, `Coeff/Sym.lean`,
`Coeff/HighestWeight.lean`, `CoeffM/Cable.lean`).

**Headlines.** `klJonesM_tensor_eq_hw`, `tr_PoutM_eq_hw`, `cut_Prest_eq`, `tr_PoutM_eq_of_decomp`, `cutM_val`,
`Prest_col`, `hwTraceM_two`, `klJonesM_tensor_eq_match`, `jonesPolyM_eval_hw`, `jonesPolyM_eval_hw_complex`,
`jonesPolyM_eval_hw_of_model`, `jonesPolyM_eval_hw_complex_of_model`; also `hwTraceM`, `PrestM`.
-/

namespace JonesRec.Recon.CoeffM
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Tensor JonesRec.Recon.Coeff Matrix

variable {K : Type*} [Field K] (A : K)

/-! ### Peeling the last cable -/

/-- The bits of `k + 2` cables are the bits of the first `k + 1` cables followed by the last cable. -/
theorem glue_succ {n k : ℕ} (g : Fin (k + 2) → Fin n → Fin 2) :
    (glue g : Fin (NS n (k + 1)) → Fin 2) = Fin.append (glue (Fin.init g)) (g (Fin.last (k + 1))) := by
  funext j
  refine Fin.addCases (fun j0 => ?_) (fun t => ?_) j
  · rw [Fin.append_left]
    obtain ⟨⟨i, t⟩, rfl⟩ := (idxM n k).surjective j0
    have e : (Fin.castAdd n (idxM n k (i, t)) : Fin (NS n (k + 1))) = idxM n (k + 1) (i.castSucc, t) := by
      ext; simp only [Fin.val_castAdd, idxM_val, Fin.val_castSucc]
    rw [e, glue_idxM, glue_idxM]
    rfl
  · rw [Fin.append_right]
    have e : (Fin.natAdd (NS n k) t : Fin (NS n (k + 1))) = idxM n (k + 1) (Fin.last (k + 1), t) := by
      ext; simp only [Fin.val_natAdd, idxM_val, Fin.val_last, NS_eq]
    rw [e, glue_idxM]

/-- On one cable, `glue` is the identity. -/
theorem glue_cons_zero {n : ℕ} (f : Fin n → Fin 2) (H : Fin 0 → Fin n → Fin 2) :
    (glue (Fin.cons f H) : Fin (NS n 0) → Fin 2) = f := by
  funext j
  obtain ⟨⟨i, t⟩, rfl⟩ := (idxM n 0).surjective j
  rw [glue_idxM, Fin.fin_one_eq_zero i, Fin.cons_zero]
  congr 1

theorem glue_cons_snoc {n k : ℕ} (f : Fin n → Fin 2) (H : Fin k → Fin n → Fin 2) (h : Fin n → Fin 2) :
    (glue (Fin.cons f (Fin.snoc H h)) : Fin (NS n (k + 1)) → Fin 2) = Fin.append (glue (Fin.cons f H)) h := by
  rw [Fin.cons_snoc_eq_snoc_cons, glue_succ, Fin.init_snoc, Fin.snoc_last]

/-! ### The cut in the tensor model is a weighted partial trace -/

section Model
variable (hA : A ≠ 0)

/-- **Closing cables `1, …, k`, entrywise**: the weighted partial trace over them. -/
theorem cutM_val (n : ℕ) : ∀ (k : ℕ) (Z : (tensorCat A hA).End (NS n k)) (g' g : Fin n → Fin 2),
    (cutM (tensorCat A hA) n k Z).1 g' g =
      ∑ H : Fin k → Fin n → Fin 2, (∏ p, Tensor.w A n (H p)) * Z.1 (glue (Fin.cons g' H)) (glue (Fin.cons g H))
  | 0, Z, g', g => by
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, glue_cons_zero]
    rfl
  | k + 1, Z, g', g => by
    rw [show cutM (tensorCat A hA) n (k + 1) Z = cutM (tensorCat A hA) n k (pcIter (tensorCat A hA) (m := NS n k) n Z)
      from rfl, cutM_val n k, sum_snoc]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [pcIter_val A hA (m := NS n k) n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fin.prod_univ_castSucc, glue_cons_snoc, glue_cons_snoc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring

end Model

/-! ### The projectors on cables `1, …, k` -/

/-- The Jones–Wenzl projectors on cables `1, …, k`: `1 ⊗ f_n ⊗ ⋯ ⊗ f_n`. -/
noncomputable def PrestM (T : TLCat K) (n k : ℕ) : T.End (NS n k) := T.prodPcM n k ((List.finRange k).map Fin.succ)

theorem PoutM_eq_PcM_zero_mul (T : TLCat K) (n k : ℕ) : T.PoutM n k = T.PcM n k 0 * PrestM T n k := by
  rw [TLCat.PoutM, List.finRange_succ, prodPcM_cons]
  rfl

theorem prodPcM_mem_A (T : TLCat K) (n k : ℕ) :
    ∀ L : List (Fin (k + 1)), T.prodPcM n k L ∈ JW.A (T.tl (NS n k)) (NS n k)
  | [] => by simpa [TLCat.prodPcM] using JW.one_mem_A (T.tl (NS n k)) (NS n k)
  | i :: L => by
    rw [prodPcM_cons]
    exact JW.A_mul_A _ (T.fsh_mem_A _ _ n (cabM_le n k i)) (prodPcM_mem_A T n k L)

/-- A projector on a cable of the list is absorbed by the product. -/
theorem PcM_mul_prodPcM (T : TLCat K) (n k : ℕ) (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0) (i : Fin (k + 1)) :
    ∀ L : List (Fin (k + 1)), i ∈ L → T.PcM n k i * T.prodPcM n k L = T.prodPcM n k L
  | [], h => absurd h (List.not_mem_nil)
  | j :: L, h => by
    rw [prodPcM_cons]
    by_cases hij : i = j
    · subst hij; rw [← mul_assoc, PcM_idem T n k hΔ]
    · rw [← mul_assoc, PcM_comm T n k i j, mul_assoc,
        PcM_mul_prodPcM T n k hΔ i L (List.mem_of_ne_of_mem hij h)]

/-- **Moving the projectors and cutting open**, in any `TLCat`: the closure with the `k + 1` cable projectors is
`c · Δ_n`, `c` the augmentation of the `(n, n)`-tangle obtained by closing cables `1, …, k` of `C · Prest`. -/
theorem tr_PoutM_eq_of_decomp (T : TLCat K) {n k : ℕ} (hδ : T.δ ≠ 0) (hΔ : JW.Good (T.tl n) n)
    (C : T.End (NS n k)) {c : K} (hc : cutM T n k (C * PrestM T n k) - c • 1 ∈ JW.I (T.tl n) n) :
    T.tr (NS n k) (T.PoutM n k * C) = c * JW.Δ T.δ n := by
  calc T.tr _ (T.PoutM n k * C) = T.tr _ (PrestM T n k * (T.PcM n k 0 * C)) := by
        rw [PoutM_eq_PcM_zero_mul, PrestM, PcM_comm_prodPcM, mul_assoc]
    _ = T.tr _ ((T.PcM n k 0 * C) * PrestM T n k) := tr_mul_comm T _ _
    _ = T.tr _ (T.f (NS n k) n * (C * PrestM T n k)) := by
        rw [mul_assoc, TLCat.PcM, Fin.val_zero, Nat.mul_zero, ← T.f_eq_fsh_zero]
    _ = c * JW.Δ T.δ n := by rw [tr_f_mul_cutM, tr_f_mul_of_decomp T hδ n hΔ hc]

/-! ### `Prest` in the tensor model -/

section Model
variable (hA : A ≠ 0)

/-- `x` does not change the bits of cable `0`. -/
def Loc0 {n k : ℕ} (x : M K (NS n k) (NS n k)) : Prop := ∀ H G, cabs H 0 ≠ cabs G 0 → x H G = 0

omit hA in
theorem Loc0.mul {n k : ℕ} {x y : M K (NS n k) (NS n k)} (hx : Loc0 x) (hy : Loc0 y) : Loc0 (x * y) := by
  intro H G hHG
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun F _ => ?_
  by_cases h : cabs H 0 = cabs F 0
  · rw [hy F G (fun h' => hHG (h.trans h')), mul_zero]
  · rw [hx H F h, zero_mul]

omit hA in
theorem loc0_one {n k : ℕ} : Loc0 (1 : M K (NS n k) (NS n k)) := by
  intro H G hHG
  rw [Matrix.one_apply, if_neg (fun e : H = G => hHG (e ▸ rfl))]

/-- A letter `e_q` with `q > n` does not touch cable `0`. -/
theorem loc0_e (n k q : ℕ) (hq : n + 1 ≤ q) (hq' : q + 1 ≤ NS n k) :
    Loc0 ((tensorCat A hA).e (NS n k) q).1 := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [tensorCat_e_val A hA _ q' (by omega)]
  intro H G hHG
  simp only [opAt]
  rw [if_neg]
  intro hag
  apply hHG
  funext t
  exact hag _ (by rw [idxM_val]; have := t.isLt; simp only [Fin.val_zero]; omega)

/-- The algebra of the letters of a window after cable `0` does not touch cable `0`. -/
theorem loc0_of_mem_A (n k p : ℕ) (hp : n ≤ p) (hpn : p + n ≤ NS n k) {x : (tensorCat A hA).End (NS n k)}
    (hx : x ∈ JW.A ((tensorCat A hA).tlShift (NS n k) p) n) : Loc0 x.1 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    induction l with
    | nil =>
      rw [JW.word_nil]
      exact loc0_one
    | cons i l ih =>
      rw [JW.word_cons, tensorCat_mul_val]
      have hi := hl i List.mem_cons_self
      exact Loc0.mul (loc0_e A hA n k (p + i) (by omega) (by omega))
        (ih fun t ht => hl t (List.mem_cons_of_mem i ht))
  | zero => intro H G _; rfl
  | add x y _ _ hx hy =>
    intro H G hHG
    show x.1 H G + y.1 H G = 0
    rw [hx H G hHG, hy H G hHG, add_zero]
  | smul c x _ hx =>
    intro H G hHG
    show c * x.1 H G = 0
    rw [hx H G hHG, mul_zero]

/-- The projector on a cable `i ≠ 0` does not touch cable `0`. -/
theorem loc0_PcM (n k : ℕ) {i : Fin (k + 1)} (hi : i ≠ 0) : Loc0 ((tensorCat A hA).PcM n k i).1 :=
  loc0_of_mem_A A hA n k (n * i) (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)))
    (cabM_le n k i) (JW.f_mem_A ((tensorCat A hA).tlShift (NS n k) (n * i)) n)

theorem loc0_prodPcM (n k : ℕ) : ∀ L : List (Fin (k + 1)), (∀ i ∈ L, i ≠ 0) →
    Loc0 ((tensorCat A hA).prodPcM n k L).1
  | [], _ => by
    show Loc0 (1 : M K (NS n k) (NS n k))
    exact loc0_one
  | i :: L, h => by
    rw [prodPcM_cons, tensorCat_mul_val]
    exact Loc0.mul (loc0_PcM A hA n k (h i List.mem_cons_self))
      (loc0_prodPcM n k L fun j hj => h j (List.mem_cons_of_mem i hj))

theorem mem_rest {k : ℕ} {i : Fin (k + 1)} : i ∈ (List.finRange k).map Fin.succ ↔ i ≠ 0 := by
  constructor
  · intro h
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
    exact Fin.succ_ne_zero p
  · intro h
    obtain ⟨p, rfl⟩ := Fin.exists_succ_eq.2 h
    exact List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩

/-- `Prest` does not touch cable `0`. -/
theorem loc0_PrestM (n k : ℕ) : Loc0 (PrestM (tensorCat A hA) n k).1 :=
  loc0_prodPcM A hA n k _ fun _ hi => mem_rest.1 hi

/-- The image of `Prest` is q-symmetric on cables `1, …, k`. -/
theorem symOn_PrestM {n k : ℕ} (hΔ : ∀ j < n, JW.Δ (loopVal A) j ≠ 0) (x : V K (NS n k)) {i : Fin (k + 1)}
    (hi : i ≠ 0) : SymOn A (n * i) (cabM_le n k i) ((PrestM (tensorCat A hA) n k).1 *ᵥ x) := by
  rw [PrestM, ← PcM_mul_prodPcM (tensorCat A hA) n k hΔ i _ (mem_rest.2 hi), tensorCat_mul_val, ← mulVec_mulVec]
  exact symOn_fsh_mulVec A hA (n * i) (cabM_le n k i) hΔ _

/-- A product of cable projectors fixes a vector that is q-symmetric on its cables. -/
theorem prodPcM_mulVec_of_symOn (n k : ℕ) : ∀ (L : List (Fin (k + 1))) {x : V K (NS n k)},
    (∀ i ∈ L, SymOn A (n * i) (cabM_le n k i) x) → ((tensorCat A hA).prodPcM n k L).1 *ᵥ x = x
  | [], x, _ => by
    show ((1 : (tensorCat A hA).End (NS n k))).1 *ᵥ x = x
    exact one_mulVec x
  | i :: L, x, h => by
    rw [prodPcM_cons, tensorCat_mul_val, ← mulVec_mulVec,
      prodPcM_mulVec_of_symOn n k L fun j hj => h j (List.mem_cons_of_mem i hj)]
    exact fsh_mulVec_of_symOn A hA (n * i) (cabM_le n k i) (h i List.mem_cons_self)

/-- `Prest` fixes the vectors that are q-symmetric on every cable. -/
theorem PrestM_mulVec_of_symM {n k : ℕ} {x : V K (NS n k)} (hx : SymM A x) :
    (PrestM (tensorCat A hA) n k).1 *ᵥ x = x :=
  prodPcM_mulVec_of_symOn A hA n k _ fun i _ => hx i

/-- **A column of `Prest` through `0…0` on cable `0` is in the span of `u₀ ⊗ u_{J 0} ⊗ ⋯ ⊗ u_{J (k-1)}`**, with the
coefficients read off the leading words. -/
theorem Prest_col {n k : ℕ} (hΔ : ∀ j < n, JW.Δ (loopVal A) j ≠ 0) {G : Fin (NS n k) → Fin 2}
    (hG : cabs G 0 = lead n 0) (H : Fin (NS n k) → Fin 2) :
    (PrestM (tensorCat A hA) n k).1 H G = ∑ J : Fin k → Fin (n + 1),
      tensM (Fin.cons (u A n 0) fun p => u A n (J p)) H *
        (PrestM (tensorCat A hA) n k).1 (glue (Fin.cons (lead n 0) fun p => lead n (J p))) G := by
  set P := (PrestM (tensorCat A hA) n k).1 with hP
  set y : V K (NS n k) := P *ᵥ (fun F => if F = G then 1 else 0) with hy
  have hyF : ∀ F, y F = P F G := fun F => by simp [y, mulVec, dotProduct]
  have hu0 : u A n 0 (lead n 0) = 1 := by rw [u_zero]; simp
  have hten : ∀ J : Fin k → Fin (n + 1), tensM (Fin.cons (u A n 0) fun p => u A n (J p)) H =
      u A n 0 (cabs H 0) * ∏ p, u A n (J p) (cabs H p.succ) := by
    intro J
    simp only [tensM, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases hH : cabs H 0 = lead n 0
  · -- the slots `1, …, k` of `y` are q-symmetric
    set Φ : (Fin k → Fin n → Fin 2) → K := fun g' => y (glue (Fin.cons (lead n 0) g')) with hΦ
    have hsym : SymSlots A Φ := by
      intro i g'
      have h1 := (symOn_iff_restr A (n * i.succ) (cabM_le n k i.succ) y).1
        (symOn_PrestM A hA hΔ _ (Fin.succ_ne_zero i)) (glue (Fin.cons (lead n 0) g'))
      convert h1 using 1
      funext b
      simp only [Φ, restr, setWin_cab, cabs_glue, Fin.cons_update]
    have hHe : H = glue (Fin.cons (lead n 0) fun p => cabs H p.succ) := by
      conv_lhs => rw [← glue_cabs H]
      congr 1
      funext i
      refine Fin.cases ?_ (fun p => ?_) i
      · rw [Fin.cons_zero, hH]
      · rw [Fin.cons_succ]
    rw [← hyF H, hHe]
    rw [show y (glue (Fin.cons (lead n 0) fun p => cabs H p.succ)) = Φ (fun p => cabs H p.succ) from rfl,
      eq_sum_of_symSlots A hA Φ hsym]
    rw [← hHe]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hten, hH, hu0, one_mul]
    exact congrArg _ (hyF _)
  · have h0 : P H G = 0 := loc0_PrestM A hA n k H G (by rw [hG]; exact hH)
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun J _ => ?_
    have hu : u A n 0 (cabs H 0) = 0 := by rw [u_zero]; simp [hH]
    rw [hten, hu, zero_mul, zero_mul]

end Model

/-! ### The trace over the image of `Prest` -/

/-- **The highest-weight sum** of an operator `C` on `k + 1` cables:
`Σ_{J : Fin k → Fin (n+1)} Π_p w(0^{n-J p}1^{J p}) · (C (u₀ ⊗ u_{J 0} ⊗ ⋯))(0ⁿ, 0^{n-J 0}1^{J 0}, …)`,
the coordinate of the leading word on each cable, weighted by the pivotal weights of the leading words. -/
noncomputable def hwTraceM (n k : ℕ) (C : M K (NS n k) (NS n k)) : K :=
  ∑ J : Fin k → Fin (n + 1), (∏ p, Tensor.w A n (lead n (J p))) *
    (C *ᵥ tensM (Fin.cons (u A n 0) fun p => u A n (J p))) (glue (Fin.cons (lead n 0) fun p => lead n (J p)))

section Model
variable (hA : A ≠ 0)

theorem isSym_cons_u (hA : A ≠ 0) {n k : ℕ} (J : Fin k → Fin (n + 1)) (i : Fin (k + 1)) :
    IsSym A ((Fin.cons (u A n 0) fun p => u A n (J p) : Fin (k + 1) → V K n) i) := by
  refine Fin.cases ?_ (fun p => ?_) i
  · rw [Fin.cons_zero]; exact isSym_u A hA n 0
  · rw [Fin.cons_succ]; exact isSym_u A hA n (J p)

/-- **The trace over the image.** For an operator `C` that keeps q-symmetry on every cable, the `(0…0, 0…0)` entry
of the partial closure (over cables `1, …, k`) of `C · Prest` is the highest-weight sum `hwTraceM`. -/
theorem cut_Prest_eq {n k : ℕ} (hΔ : ∀ j < n, JW.Δ (loopVal A) j ≠ 0) (C : (tensorCat A hA).End (NS n k))
    (hC : ∀ x, SymM A x → SymM A (C.1 *ᵥ x)) :
    (cutM (tensorCat A hA) n k (C * PrestM (tensorCat A hA) n k)).1 (lead n 0) (lead n 0) =
      hwTraceM A n k C.1 := by
  rw [cutM_val A hA]
  set P := (PrestM (tensorCat A hA) n k).1 with hP
  set L : (Fin k → Fin (n + 1)) → Fin (NS n k) → Fin 2 :=
    fun J => glue (Fin.cons (lead n 0) fun p => lead n (J p)) with hL
  set Vv : (Fin k → Fin (n + 1)) → V K (NS n k) :=
    fun J => C.1 *ᵥ tensM (Fin.cons (u A n 0) fun p => u A n (J p)) with hV
  set W : (Fin k → Fin (n + 1)) → K := fun J => ∏ p, Tensor.w A n (lead n (J p)) with hW
  set X : (Fin k → Fin n → Fin 2) → Fin (NS n k) → Fin 2 := fun H => glue (Fin.cons (lead n 0) H) with hX
  have hX0 : ∀ H, cabs (X H) 0 = lead n 0 := fun H => by simp [X]
  have hL0 : ∀ J, cabs (L J) 0 = lead n 0 := fun J => by simp [L]
  -- one diagonal entry
  have key : ∀ H, (∏ p, Tensor.w A n (H p)) * (C * PrestM (tensorCat A hA) n k).1 (X H) (X H) =
      ∑ J, W J * (P (L J) (X H) * Vv J (X H)) := by
    intro H
    rw [tensorCat_mul_val, Matrix.mul_apply]
    have e1 : ∑ F, C.1 (X H) F * P F (X H) = ∑ J, P (L J) (X H) * Vv J (X H) := by
      calc ∑ F, C.1 (X H) F * P F (X H)
          = ∑ F, ∑ J, P (L J) (X H) * (C.1 (X H) F * tensM (Fin.cons (u A n 0) fun p => u A n (J p)) F) := by
            refine Finset.sum_congr rfl fun F _ => ?_
            rw [show P F (X H) = _ from Prest_col A hA hΔ (hX0 H) F, Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ => ?_
            ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [← Finset.mul_sum]
            rfl
    rw [e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hI := (inter_iff A _).1 (inter_of_mem A hA (PrestM (tensorCat A hA) n k).2) (L J) (X H)
    rw [← hP] at hI
    have hwL : Tensor.w A (NS n k) (L J) = Tensor.w A n (lead n 0) * W J := by
      simp only [hL, hW, w_glue, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hwX : Tensor.w A (NS n k) (X H) = Tensor.w A n (lead n 0) * ∏ p, Tensor.w A n (H p) := by
      simp only [hX, w_glue, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hwL, hwX] at hI
    have h0 := w_ne_zero A hA n (lead n 0)
    apply mul_left_cancel₀ h0
    linear_combination (-(Vv J (X H))) * hI
  -- summing a row of `P` through `0…0` over the other cables gives the whole row
  have hrow : ∀ J, ∑ H, P (L J) (X H) * Vv J (X H) = Vv J (L J) := by
    intro J
    have hs : SymM A (Vv J) := hC _ (symM_tensM A (isSym_cons_u A hA J))
    have hfix : P *ᵥ Vv J = Vv J := PrestM_mulVec_of_symM A hA hs
    conv_rhs => rw [← hfix]
    rw [mulVec, dotProduct, sum_glue, sum_cons]
    symm
    rw [Finset.sum_eq_single (lead n 0)]
    · intro a _ ha
      refine Finset.sum_eq_zero fun H _ => ?_
      rw [show P (L J) (glue (Fin.cons a H)) = 0 from loc0_PrestM A hA n k _ _ (by
        rw [hL0, cabs_glue, Fin.cons_zero]; exact fun h => ha h.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine (Finset.sum_congr rfl fun H _ => key H).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.mul_sum, hrow]

/-- **The closure with the `k + 1` cable projectors is `Δ_n` times the highest-weight sum**, for every operator
`C` in the Temperley–Lieb algebra that keeps q-symmetry on every cable.  No knot hypothesis: the projector on cable
`0` is kept, and cut open by the highest-weight vector `0…0`. -/
theorem tr_PoutM_eq_hw {n k : ℕ} (hδ : (tensorCat A hA).δ ≠ 0) (hΔ : ∀ j ≤ n, JW.Δ (tensorCat A hA).δ j ≠ 0)
    (C : (tensorCat A hA).End (NS n k)) (hCA : C ∈ JW.A ((tensorCat A hA).tl (NS n k)) (NS n k))
    (hC : ∀ x, SymM A x → SymM A (C.1 *ᵥ x)) :
    (tensorCat A hA).tr (NS n k) ((tensorCat A hA).PoutM n k * C) =
      hwTraceM A n k C.1 * JW.Δ (tensorCat A hA).δ n := by
  have hZ : C * PrestM (tensorCat A hA) n k ∈ JW.A ((tensorCat A hA).tl (NS n k)) (NS n k) :=
    JW.A_mul_A _ hCA (prodPcM_mem_A _ n k _)
  obtain ⟨c, hc⟩ := JW.A_decomp ((tensorCat A hA).tl n) (cutM_mem_A (tensorCat A hA) n k hZ)
  rw [tr_PoutM_eq_of_decomp (tensorCat A hA) hδ (fun j hj => hΔ j hj.le) C hc, aug_eq_apply A hA hc]
  exact congrArg (· * _) (cut_Prest_eq A hA (fun j hj => hΔ j hj.le) C hC)

/-- **The Kauffman–Lins value of an `m`-strand braid in the tensor model, as a highest-weight sum**, for every
valid word (knot or link) at every `A` with `[j] ≠ 0` for `1 ≤ j ≤ n + 2`:
`klJonesM A n k w = ((-1)^n A^{n²+2n})^{-writhe w} · hwTraceM (cableM A n k w)`. -/
theorem klJonesM_tensor_eq_hw (n k : ℕ) (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint A j ≠ 0) (w : List ℤ)
    (hv : Valid k w) :
    (tensorCat A hA).klJonesM A n k w = ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) *
      hwTraceM A n k ((tensorCat A hA).cableM A n k w).1 := by
  have hδ : (tensorCat A hA).δ ≠ 0 :=
    δ_ne_of_qint A (tensorCat_δ A hA) (hq 1 le_rfl (by omega)) (hq 2 (by omega) (by omega))
  have hΔ := Δ_ne_of_qint A hA (tensorCat_δ A hA) n (fun j h1 h2 => hq j h1 (by omega))
  rw [TLCat.klJonesM, tr_PoutM_eq_hw A hA hδ hΔ _ (cableM_mem_A _ A n k w)
      (fun x hx => symM_cableM A hA n k w hv hx),
    mul_div_assoc, mul_div_cancel_right₀ _ (hΔ n le_rfl)]

end Model

/-! ### Three strands: the new sum is the old one -/

/-- On one cable, `glue` is that cable. -/
theorem glue_zero {n : ℕ} (g : Fin 1 → Fin n → Fin 2) : (glue g : Fin (NS n 0) → Fin 2) = g 0 := by
  funext j
  obtain ⟨⟨i, t⟩, rfl⟩ := (idxM n 0).surjective j
  rw [glue_idxM, Fin.fin_one_eq_zero i]
  congr 1

/-- On three cables, `glue` is `cat3` of `Coeff/HighestWeight.lean`. -/
theorem glue_three {n : ℕ} (g : Fin 3 → Fin n → Fin 2) :
    (glue g : Fin (NS n 2) → Fin 2) = cat3 (g 0) (g 1) (g 2) := by
  rw [glue_succ, glue_succ, glue_zero]
  rfl

theorem tensM_three {n : ℕ} (v : Fin 3 → V K n) : (tensM v : V K (NS n 2)) = tens3 (v 0) (v 1) (v 2) := by
  funext F
  rw [← glue_cabs F, tensM_glue, glue_three, Fin.prod_univ_three]
  simp only [tens3, win_cat3_zero, win_cat3_one, win_cat3_two]

/-- **Three strands.** At `k = 2` the `m`-cable highest-weight sum is the 3-strand one, `hwTrace`. -/
theorem hwTraceM_two (n : ℕ) (C : M K (NS n 2) (NS n 2)) : hwTraceM A n 2 C = hwTrace A n C := by
  unfold hwTraceM hwTrace
  rw [sum_cons]
  simp only [Finset.sum_range (fun j2 => ∑ j3 ∈ Finset.range (n + 1), _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_cons, Finset.sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_unique, glue_three, tensM_three, Fin.prod_univ_two]
  rfl

/-! ### The integral polynomial -/

/-- **Highest-weight trace formula for `jonesPolyM`, given model independence.** For a knot word on `k + 1` strands,
at every `A` with `[j] ≠ 0` for `1 ≤ j ≤ n + 2` at which the Kauffman–Lins values in the tensor model and in the
matching model agree (the hypothesis `hmod`), `jonesPolyM k w n` evaluates to the framing times the highest-weight sum
of the cabled braid in the tensor model. -/
theorem jonesPolyM_eval_hw_of_model (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ)
    (hA : A ≠ 0) (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint A j ≠ 0)
    (hmod : (tensorCat A hA).klJonesM A n k w = (Match.matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJonesM A n k w) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyM k w n) =
      ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) * hwTraceM A n k ((tensorCat A hA).cableM A n k w).1 := by
  rw [← klJonesM_eq_eval k w hv hw n A hA hq, ← hmod, klJonesM_tensor_eq_hw A hA n k hq w hv]

/-- The same over `ℂ`, at a unit `z` (the form the discrete Cauchy bound consumes). -/
theorem jonesPolyM_eval_hw_complex_of_model (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ)
    (z : ℂˣ) (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint (z : ℂ) j ≠ 0)
    (hmod : (tensorCat (z : ℂ) z.ne_zero).klJonesM (z : ℂ) n k w =
      (Match.matchCat (-((z : ℂ) ^ (2 : ℤ) + (z : ℂ) ^ (-2 : ℤ)))).klJonesM (z : ℂ) n k w) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (jonesPolyM k w n) =
      ((-1) ^ n * (z : ℂ) ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) *
        hwTraceM (z : ℂ) n k ((tensorCat (z : ℂ) z.ne_zero).cableM (z : ℂ) n k w).1 := by
  have hz : Units.mk0 (z : ℂ) z.ne_zero = z := Units.mk0_val z _
  conv_lhs => rw [← hz]
  exact jonesPolyM_eval_hw_of_model (z : ℂ) k w hv hw n z.ne_zero hq hmod

/-- **Model independence on `m` strands.**  For every valid word on `k + 1` strands (knot or link), wherever
`[1], …, [2(k + 1)n + 2] ≠ 0`, the Kauffman–Lins value `klJonesM` is the same in the tensor model and in the
non-crossing matchings model: both are the plat engine on the nested plat of the word
(`jonesM_eq_klJonesM_tensor`, `jonesM_eq_klJonesM_match`). -/
theorem klJonesM_tensor_eq_match (hA : A ≠ 0) (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ)
    (hq : ∀ j, 1 ≤ j → j ≤ 2 * (k + 1) * n + 2 → Engine.qint A j ≠ 0) :
    (tensorCat A hA).klJonesM A n k w = (Match.matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJonesM A n k w := by
  rw [← jonesM_eq_klJonesM_tensor A hA k w hv n hq, jonesM_eq_klJonesM_match A hA k w hv n hq]

/-- **Highest-weight trace formula for `jonesPolyM`.**  For a knot word on `k + 1` strands, at every `A ≠ 0` with
`[j] ≠ 0` for `1 ≤ j ≤ 2(k + 1)n + 2`, `jonesPolyM k w n` evaluates to the framing times the highest-weight sum of
the cabled braid in the tensor model. -/
theorem jonesPolyM_eval_hw (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) (hA : A ≠ 0)
    (hq : ∀ j, 1 ≤ j → j ≤ 2 * (k + 1) * n + 2 → Engine.qint A j ≠ 0) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyM k w n) =
      ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) * hwTraceM A n k ((tensorCat A hA).cableM A n k w).1 :=
  jonesPolyM_eval_hw_of_model A k w hv hw n hA (fun j h1 h2 => hq j h1 (by nlinarith))
    (klJonesM_tensor_eq_match A hA k w hv n hq)

/-- The same over `ℂ`, at a unit `z` (the form the discrete Cauchy bound `abs_coeff_le_of_expGrid` consumes). -/
theorem jonesPolyM_eval_hw_complex (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) (z : ℂˣ)
    (hq : ∀ j, 1 ≤ j → j ≤ 2 * (k + 1) * n + 2 → Engine.qint (z : ℂ) j ≠ 0) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (jonesPolyM k w n) =
      ((-1) ^ n * (z : ℂ) ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) *
        hwTraceM (z : ℂ) n k ((tensorCat (z : ℂ) z.ne_zero).cableM (z : ℂ) n k w).1 :=
  jonesPolyM_eval_hw_complex_of_model k w hv hw n z (fun j h1 h2 => hq j h1 (by nlinarith))
    (klJonesM_tensor_eq_match (z : ℂ) z.ne_zero k w hv n hq)

end JonesRec.Recon.CoeffM

#print axioms JonesRec.Recon.CoeffM.glue_succ
#print axioms JonesRec.Recon.CoeffM.cutM_val
#print axioms JonesRec.Recon.CoeffM.tr_PoutM_eq_of_decomp
#print axioms JonesRec.Recon.CoeffM.Prest_col
#print axioms JonesRec.Recon.CoeffM.cut_Prest_eq
#print axioms JonesRec.Recon.CoeffM.tr_PoutM_eq_hw
#print axioms JonesRec.Recon.CoeffM.klJonesM_tensor_eq_hw
#print axioms JonesRec.Recon.CoeffM.hwTraceM_two
#print axioms JonesRec.Recon.CoeffM.jonesPolyM_eval_hw_of_model
#print axioms JonesRec.Recon.CoeffM.jonesPolyM_eval_hw_complex_of_model
#print axioms JonesRec.Recon.CoeffM.klJonesM_tensor_eq_match
#print axioms JonesRec.Recon.CoeffM.jonesPolyM_eval_hw
#print axioms JonesRec.Recon.CoeffM.jonesPolyM_eval_hw_complex
