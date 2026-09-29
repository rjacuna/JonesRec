import JonesRec.Recon.Coeff.Sym
import JonesRec.Recon.Integrality
import JonesRec.TL.KLJonesModels

/-!
# The highest-weight trace formula in the tensor model

A step of the linear coefficient bound.  The coloured Jones value of a 3-braid word is written, in the tensor model
`tensorCat A hA` (strands are factors of `K²`, `TL/Tensor/Basic.lean`), as a sum of `(n + 1)²` single coordinates
of the cabled braid applied to the q-symmetric vectors `u_j` of `Coeff/Pass.lean`:

`jonesPoly(A) = ((-1)^n A^{n²+2n})^{-writhe w} · Σ_{j₂, j₃ ≤ n} w(0^{n-j₂}1^{j₂}) w(0^{n-j₃}1^{j₃}) ·
  (cable (u₀ ⊗ u_{j₂} ⊗ u_{j₃}))(0ⁿ, 0^{n-j₂}1^{j₂}, 0^{n-j₃}1^{j₃})`

(`jonesPoly_eval_hw`, with the sum `hwTrace`), at every engine-generic `A` (`[k] ≠ 0` for `1 ≤ k ≤ 30n + 8`) of every
field, and over `ℂ` at a unit (`jonesPoly_eval_hw_complex`).  Here `w` is the pivotal weight of the tensor model's
closure (`Tensor.w`, a product of `-A²` and `-A⁻²`), so at `|A| = 1` every weight and the framing have modulus `1`
(`norm_w_eq_one`, `norm_frame_eq_one`).

The chain, from `Engine.jones = klJones` in `tensorCat` (`jones_eq_klJones_tensor`):
* **Moving the projectors.**  `tr (f ⊗ f ⊗ f · C) = tr ((f ⊗ 1 ⊗ 1) · C · (1 ⊗ f ⊗ f))` by cyclicity (`Pc_comm`,
  `tr_mul_comm`); then cables 2 and 3 are closed off (`tr_f_mul_cut`) and the augmentation of the resulting
  `(n, n)`-tangle gives `Δ_n` (`JW.A_decomp`, `tr_f_mul_of_decomp`).  No knot hypothesis is needed for this part
  (`jones_eq_hw` holds for every word); knot-ness enters only through `jones_eq_eval`.
* **Highest weight** (`aug_eq_apply`): every nonempty word in the cap–cups kills `0…0 = u₀` (`mulVec_u_zero_of_mem_I`),
  so the augmentation is the `(0…0, 0…0)` entry.
* **Partial trace** (`pc_val`, `pcIter_val`, `cut_val`): closing the last strand is `Σ_a d_a Z(g'a, ga)`, so the
  cut-open tangle is a partial trace over cables 2 and 3 weighted by `w`.
* **Trace over the image of `1 ⊗ f_n ⊗ f_n`** (`cut_P23_eq`): a column of `P23 = 1 ⊗ f_n ⊗ f_n` through `0…0` on cable
  1 is `Σ_{j₂, j₃} (u₀ ⊗ u_{j₂} ⊗ u_{j₃}) · P23(lead, ·)` (`P23_col`: its image is q-symmetric on cables 2 and 3,
  `eq_sum_of_symOn`, and it does not touch cable 1, `loc1_P23`); the weights move across `P23` by the intertwining
  `w(H) P(H, G) = P(H, G) w(G)` (`w_mul_P23`); and `P23` fixes `C (u₀ ⊗ u_{j₂} ⊗ u_{j₃})`, because the cabled braid
  keeps q-symmetry on the three cables (`sym3_cable`, from `symOn_Xab_left`, `symOn_Xab_right` and far commutation).

Bit-strings of the three cables are `cat3 a b c = Fin.append (Fin.append a b) c`, read back by the windows `win` of
`Coeff/Pass.lean` (`win_cat3_zero`, `cat3_win`); the vector `a ⊗ b ⊗ c` is `tens3`.  Mathlib supplies `Fin.append`,
`Fin.appendEquiv`, `Fin.prod_univ_add`, `Submodule.span_induction` and the matrix algebra; the Temperley–Lieb facts
are the project's own library (`KnotMerge.lean`, `CutOpen.lean`, `TL/Closure.lean`, `Coeff/Sym.lean`).

**Headlines.** `jonesPoly_eval_hw`, `jonesPoly_eval_hw_complex`, `jones_eq_hw`, `tr_Pout_eq_hw`,
`tr_Pout_eq_of_decomp`, `cut_P23_eq`,
`aug_eq_apply`, `cut_val`, `sym3_cable`; also `hwTrace`, `norm_w_eq_one`, `norm_frame_eq_one`.
-/

namespace JonesRec.Recon.Coeff
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Tensor Matrix

variable {K : Type*} [Field K] (A : K)

/-! ### The three cables -/

/-- Cable 1 is the window `0, …, n - 1`. -/
theorem cab0_le (n : ℕ) : 0 + n ≤ n + n + n := by omega
/-- Cable 2 is the window `n, …, 2n - 1`. -/
theorem cab1_le (n : ℕ) : n + n ≤ n + n + n := by omega
/-- Cable 3 is the window `2n, …, 3n - 1`. -/
theorem cab2_le (n : ℕ) : n + n + n ≤ n + n + n := le_rfl

/-- The bit-string `a b c` of `n + n + n` strands: `a` on cable 1, `b` on cable 2, `c` on cable 3. -/
abbrev cat3 {n : ℕ} (a b c : Fin n → Fin 2) : Fin (n + n + n) → Fin 2 := Fin.append (Fin.append a b) c

/-- The vector `a ⊗ b ⊗ c` on the three cables. -/
def tens3 {n : ℕ} (a b c : V K n) : V K (n + n + n) := fun F =>
  a (win 0 (cab0_le n) F) * b (win n (cab1_le n) F) * c (win (n + n) (cab2_le n) F)

omit [Field K] in
/-- The cable-1 window of `a b c` is `a`. -/
@[simp] theorem win_cat3_zero {n : ℕ} (a b c : Fin n → Fin 2) : win 0 (cab0_le n) (cat3 a b c) = a := by
  funext i
  have : winIdx 0 (cab0_le n) i = Fin.castAdd n (Fin.castAdd n i) := Fin.ext (by simp [winIdx])
  simp only [win, this, Fin.append_left]

omit [Field K] in
/-- The cable-2 window of `a b c` is `b`. -/
@[simp] theorem win_cat3_one {n : ℕ} (a b c : Fin n → Fin 2) : win n (cab1_le n) (cat3 a b c) = b := by
  funext i
  have : winIdx n (cab1_le n) i = Fin.castAdd n (Fin.natAdd n i) := Fin.ext (by simp [winIdx]; omega)
  simp only [win, this, Fin.append_left, Fin.append_right]

omit [Field K] in
/-- The cable-3 window of `a b c` is `c`. -/
@[simp] theorem win_cat3_two {n : ℕ} (a b c : Fin n → Fin 2) : win (n + n) (cab2_le n) (cat3 a b c) = c := by
  funext i
  have : winIdx (n + n) (cab2_le n) i = Fin.natAdd (n + n) i := Fin.ext (by simp [winIdx])
  simp only [win, this, Fin.append_right]

omit [Field K] in
/-- Every bit-string of the three cables is `cat3` of its three windows. -/
theorem cat3_win {n : ℕ} (F : Fin (n + n + n) → Fin 2) :
    cat3 (win 0 (cab0_le n) F) (win n (cab1_le n) F) (win (n + n) (cab2_le n) F) = F := by
  have h0 : win 0 (cab0_le n) F = fun i => F (Fin.castAdd n (Fin.castAdd n i)) :=
    funext fun i => congrArg F (Fin.ext (by simp [winIdx]))
  have h1 : win n (cab1_le n) F = fun i => F (Fin.castAdd n (Fin.natAdd n i)) :=
    funext fun i => congrArg F (Fin.ext (by simp [winIdx]; omega))
  have h2 : win (n + n) (cab2_le n) F = fun i => F (Fin.natAdd (n + n) i) :=
    funext fun i => congrArg F (Fin.ext (by simp [winIdx]))
  rw [h0, h1, h2]
  have e1 : Fin.append (fun i => F (Fin.castAdd n (Fin.castAdd n i)))
      (fun i => F (Fin.castAdd n (Fin.natAdd n i))) = fun i => F (Fin.castAdd n i) :=
    Fin.append_castAdd_natAdd (f := fun i => F (Fin.castAdd n i))
  show Fin.append (Fin.append _ _) _ = F
  rw [e1]
  exact Fin.append_castAdd_natAdd

omit [Field K] in
/-- The three windows determine a bit-string. -/
theorem cat3_injective {n : ℕ} {a b c a' b' c' : Fin n → Fin 2} (h : cat3 a b c = cat3 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← win_cat3_zero a b c, h, win_cat3_zero]
  · rw [← win_cat3_one a b c, h, win_cat3_one]
  · rw [← win_cat3_two a b c, h, win_cat3_two]

/-- A sum over the bit-strings of the three cables is a triple sum over the cables. -/
theorem sum_cat3 {n : ℕ} (G : (Fin (n + n + n) → Fin 2) → K) :
    ∑ F, G F = ∑ a, ∑ b, ∑ c, G (cat3 a b c) := by
  rw [← (Fin.appendEquiv (n + n) n).sum_comp, Fintype.sum_prod_type,
    ← (Fin.appendEquiv n n).sum_comp, Fintype.sum_prod_type]
  rfl

/-! ### Weights -/

/-- The pivotal weight is multiplicative over concatenation. -/
theorem w_append {m k : ℕ} (a : Fin m → Fin 2) (b : Fin k → Fin 2) :
    Tensor.w A (m + k) (Fin.append a b) = Tensor.w A m a * Tensor.w A k b := by
  simp only [Tensor.w, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- The pivotal weight of `a b c` is the product over the cables. -/
theorem w_cat3 {n : ℕ} (a b c : Fin n → Fin 2) :
    Tensor.w A (n + n + n) (cat3 a b c) = Tensor.w A n a * Tensor.w A n b * Tensor.w A n c := by
  rw [w_append, w_append]

/-- The strand weights `-A²`, `-A⁻²` are nonzero. -/
theorem d_ne_zero (hA : A ≠ 0) (a : Fin 2) : d A a ≠ 0 := by
  fin_cases a <;> simp [d, hA]

/-- Pivotal weights are nonzero. -/
theorem w_ne_zero (hA : A ≠ 0) (n : ℕ) (f : Fin n → Fin 2) : Tensor.w A n f ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => d_ne_zero A hA (f i)

/-! ### Partial closures in the tensor model are weighted partial traces -/

section Model
variable (hA : A ≠ 0)

/-- **The partial closure of the last strand is the weighted partial trace** `Σ_a d_a Z(g'a, ga)`. -/
theorem pc_val {m : ℕ} (Z : (tensorCat A hA).End (m + 1)) (g' g : Fin m → Fin 2) :
    (pc (tensorCat A hA) Z).1 g' g = ∑ a, d A a * Z.1 (Fin.snoc g' a) (Fin.snoc g a) := by
  show (capP A m m * (wrM Z.1 * cupP A m m)) g' g = _
  rw [capP_self, cupP_self]
  simp only [Matrix.mul_apply, sum_snoc, capEnd_snoc, wrM_snoc, cupEnd_snoc]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Fin.sum_univ_two, U, C, d]
  ring

/-- Closing the last `k` strands: `Σ_h w(h) Z(g'h, gh)`. -/
theorem pcIter_val {m : ℕ} : ∀ (k : ℕ) (Z : (tensorCat A hA).End (m + k)) (g' g : Fin m → Fin 2),
    (pcIter (tensorCat A hA) k Z).1 g' g =
      ∑ h : Fin k → Fin 2, Tensor.w A k h * Z.1 (Fin.append g' h) (Fin.append g h)
  | 0, Z, g', g => by
    have e : ∀ (f : Fin m → Fin 2) (h : Fin 0 → Fin 2), Fin.append f h = f := fun f h => by
      funext i; rw [Fin.append_right_nil f h rfl]; rfl
    simp [Tensor.w, e]
    rfl
  | k + 1, Z, g', g => by
    rw [show pcIter (tensorCat A hA) (k + 1) Z = pcIter (tensorCat A hA) k (pc (tensorCat A hA) Z) from rfl,
      pcIter_val k, sum_snoc]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [pc_val, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [w_snoc, Fin.append_snoc, Fin.append_snoc]
    ring

/-- **The (1,1)-tangle of a cabled braid, entrywise**: closing cables 2 and 3 is the weighted partial trace over
them. -/
theorem cut_val (n : ℕ) (Z : (tensorCat A hA).End (n + n + n)) (g' g : Fin n → Fin 2) :
    (cut (tensorCat A hA) n Z).1 g' g =
      ∑ b, ∑ c, Tensor.w A n b * Tensor.w A n c * Z.1 (cat3 g' b c) (cat3 g b c) := by
  rw [cut, pcIter_val]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pcIter_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-! ### Highest weight: the augmentation is the `0…0` entry -/

omit [Field K] in
/-- The leading word of weight `0` is `0…0`. -/
theorem lead_zero (n : ℕ) : lead n 0 = fun _ => 0 := by
  funext i; simp [lead]

/-- `u_0` is the basis vector of the word `0…0`. -/
theorem u_zero (n : ℕ) : u A n 0 = fun f => if f = lead n 0 then 1 else 0 := by
  induction n with
  | zero => funext f; simp [u, Subsingleton.elim f (lead 0 0)]
  | succ n ih =>
    funext f
    obtain ⟨g, c, rfl⟩ : ∃ g c, f = Fin.snoc g c := ⟨Fin.init f, f (Fin.last n), (Fin.snoc_init_self f).symm⟩
    rw [lead_succ_zero]
    simp only [u, pow_zero, mul_zero, one_smul, if_true, add_zero, tens_snoc, ih, Fin.snoc_inj]
    by_cases hc : c = 0 <;> simp [hc]

/-- The ideal of the nonempty words kills `0…0`: every cap kills it. -/
theorem mulVec_u_zero_of_mem_I {n : ℕ} {y : (tensorCat A hA).End n}
    (hy : y ∈ JW.I ((tensorCat A hA).tl n) n) : y.1 *ᵥ u A n 0 = 0 := by
  have he : ((tensorCat A hA).tl n).e = ((tensorCat A hA).tlShift n 0).e := funext fun i => by simp
  have hI : JW.I ((tensorCat A hA).tl n) n = JW.I ((tensorCat A hA).tlShift n 0) n := by
    unfold JW.I JW.words JW.word; rw [he]
  refine mulVec_eq_zero_of_mem_I A hA 0 n (fun i h1 h2 => ?_) (hI ▸ hy)
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [show 0 + (i' + 1) = i' + 1 by omega, tensorCat_e_val A hA n i' (by omega)]
  exact isSym_u A hA n 0 i' (by omega)

/-- **Highest weight.** If `x - c • 1` lies in the ideal of the nonempty words, the augmentation `c` is the
`(0…0, 0…0)` entry of `x`. -/
theorem aug_eq_apply {n : ℕ} {x : (tensorCat A hA).End n} {c : K}
    (hc : x - c • 1 ∈ JW.I ((tensorCat A hA).tl n) n) : c = x.1 (lead n 0) (lead n 0) := by
  have h := congrFun (mulVec_u_zero_of_mem_I A hA hc) (lead n 0)
  rw [show (x - c • 1 : (tensorCat A hA).End n).1 = x.1 - c • (1 : M K n n) from rfl, sub_mulVec,
    smul_mulVec, one_mulVec, u_zero] at h
  simp [mulVec, dotProduct] at h
  linear_combination -h

end Model

/-! ### q-symmetry on the three cables is preserved by the cabled braid -/

/-- `x` is q-symmetric on each of the three cables. -/
def Sym3 {n : ℕ} (x : V K (n + n + n)) : Prop :=
  SymOn A 0 (cab0_le n) x ∧ SymOn A n (cab1_le n) x ∧ SymOn A (n + n) (cab2_le n) x

/-- Transport of `SymOn` along an equality of window starts. -/
theorem SymOn.congr_p {N p p' m : ℕ} {h : p + m ≤ N} {h' : p' + m ≤ N} (hp : p = p') {x : V K N}
    (hx : SymOn A p h x) : SymOn A p' h' x := by
  subst hp; exact hx

omit [Field K] in
/-- Bits on a window disjoint from `p, …, p + m - 1` are unchanged by `Agree p m`. -/
theorem win_eq_of_agree {N p m r k : ℕ} (hr : r + k ≤ N) (hd : p + m ≤ r ∨ r + k ≤ p) {f g : Fin N → Fin 2}
    (hfg : Agree p m f g) : win r hr f = win r hr g :=
  funext fun i => hfg _ (by have := i.isLt; simp only [winIdx]; omega)

/-- `u_{j₁} ⊗ u_{j₂} ⊗ u_{j₃}` is q-symmetric on each cable. -/
theorem sym3_tens3 (hA : A ≠ 0) (n j1 j2 j3 : ℕ) : Sym3 A (tens3 (u A n j1) (u A n j2) (u A n j3)) := by
  refine ⟨?_, ?_, ?_⟩
  · have e : tens3 (u A n j1) (u A n j2) (u A n j3) = place 0 (cab0_le n)
        (fun F => u A n j2 (win n (cab1_le n) F) * u A n j3 (win (n + n) (cab2_le n) F)) (u A n j1) := by
      funext F; simp only [tens3, place]; ring
    rw [e]
    refine symOn_place A 0 (cab0_le n) (fun f g hfg => ?_) (isSym_u A hA n j1)
    rw [win_eq_of_agree (cab1_le n) (Or.inl (by omega)) hfg, win_eq_of_agree (cab2_le n) (Or.inl (by omega)) hfg]
  · have e : tens3 (u A n j1) (u A n j2) (u A n j3) = place n (cab1_le n)
        (fun F => u A n j1 (win 0 (cab0_le n) F) * u A n j3 (win (n + n) (cab2_le n) F)) (u A n j2) := by
      funext F; simp only [tens3, place]; ring
    rw [e]
    refine symOn_place A n (cab1_le n) (fun f g hfg => ?_) (isSym_u A hA n j2)
    rw [win_eq_of_agree (cab0_le n) (Or.inr (by omega)) hfg, win_eq_of_agree (cab2_le n) (Or.inl (by omega)) hfg]
  · have e : tens3 (u A n j1) (u A n j2) (u A n j3) = place (n + n) (cab2_le n)
        (fun F => u A n j1 (win 0 (cab0_le n) F) * u A n j2 (win n (cab1_le n) F)) (u A n j3) := by
      funext F; simp only [tens3, place]
    rw [e]
    refine symOn_place A (n + n) (cab2_le n) (fun f g hfg => ?_) (isSym_u A hA n j3)
    rw [win_eq_of_agree (cab0_le n) (Or.inr (by omega)) hfg, win_eq_of_agree (cab1_le n) (Or.inr (by omega)) hfg]

section Model
variable (hA : A ≠ 0)

/-- A cabled crossing keeps the q-symmetry of a block it does not touch. -/
theorem symOn_Xab_far {B : K} {N k a b p m : ℕ} (h : p + m ≤ N) (hd : p + m ≤ k ∨ k + a + b ≤ p) {x : V K N}
    (hx : SymOn A p h x) : SymOn A p h (((tensorCat A hA).Xab B N k a b).1 *ᵥ x) := by
  rw [symOn_iff_tensorCat A hA] at hx ⊢
  intro i h1 h2
  rw [mulVec_mulVec, ← tensorCat_mul_val, (tensorCat A hA).e_Xab_comm N k a b (p + i) (by omega),
    tensorCat_mul_val, ← mulVec_mulVec, hx i h1 h2, mulVec_zero]

/-- **A cabled letter permutes the three q-symmetric cables.** -/
theorem sym3_cross (n : ℕ) (l : ℤ) {x : V K (n + n + n)} (hx : Sym3 A x) :
    Sym3 A (((tensorCat A hA).cross A n l).1 *ᵥ x) := by
  obtain ⟨h0, h1, h2⟩ := hx
  unfold Sym3
  have hB : (if 0 < l then A else A⁻¹) ≠ 0 := by split_ifs <;> simp [hA]
  have hδ : TLCat.HδB (tensorCat A hA) (if 0 < l then A else A⁻¹) := by
    split_ifs
    · exact tensorCat_HδB A hA
    · exact tensorCat_HδB_inv A hA
  unfold TLCat.cross
  generalize (if 0 < l then A else A⁻¹) = B at hB hδ
  by_cases hl : l.natAbs = 2
  · simp only [hl, if_true]
    refine ⟨symOn_Xab_far A hA (k := n) (a := n) (b := n) (cab0_le n) (Or.inl (by omega)) h0, ?_, ?_⟩
    · exact symOn_Xab_right A hA hB hδ (k := n) (a := n) (b := n) (cab2_le n) (cab1_le n) h2
    · exact symOn_Xab_left A hA hB hδ (k := n) (a := n) (b := n) (cab2_le n) (cab1_le n) (cab2_le n) h1
  · simp only [hl, if_false]
    refine ⟨?_, ?_, symOn_Xab_far A hA (k := 0) (a := n) (b := n) (cab2_le n) (Or.inr (by omega)) h2⟩
    · exact symOn_Xab_right A hA hB hδ (k := 0) (a := n) (b := n) (by omega) (cab0_le n)
        (SymOn.congr_p A (by omega) h1)
    · exact SymOn.congr_p A (by omega)
        (symOn_Xab_left A hA hB hδ (k := 0) (a := n) (b := n) (by omega) (cab0_le n) (by omega) h0)

/-- **The cabled braid keeps q-symmetry on the three cables.** -/
theorem sym3_cable (n : ℕ) : ∀ (w : List ℤ) {x : V K (n + n + n)}, Sym3 A x →
    Sym3 A (((tensorCat A hA).cable A n w).1 *ᵥ x)
  | [], x, hx => by
    show Sym3 A ((1 : M K (n + n + n) (n + n + n)) *ᵥ x)
    rw [one_mulVec]; exact hx
  | l :: w, x, hx => by
    show Sym3 A (((tensorCat A hA).cable A n w * (tensorCat A hA).cross A n l).1 *ᵥ x)
    rw [tensorCat_mul_val, ← mulVec_mulVec]
    exact sym3_cable n w (sym3_cross A hA n l hx)

end Model

/-! ### The projectors on cables 2 and 3 -/

section Model
variable (hA : A ≠ 0)

/-- The Jones–Wenzl projectors on cables 2 and 3, `1 ⊗ f_n ⊗ f_n`, as a matrix. -/
noncomputable def P23 (n : ℕ) : M K (n + n + n) (n + n + n) :=
  ((tensorCat A hA).fsh (n + n + n) n n * (tensorCat A hA).fsh (n + n + n) (n + n) n).1

/-- The image of `1 ⊗ f_n ⊗ f_n` is q-symmetric on cables 2 and 3 (`e_i f = 0`). -/
theorem symOn_P23 {n : ℕ} (hΔ : ∀ k < n, JW.Δ (loopVal A) k ≠ 0) (x : V K (n + n + n)) :
    SymOn A n (cab1_le n) (P23 A hA n *ᵥ x) ∧ SymOn A (n + n) (cab2_le n) (P23 A hA n *ᵥ x) := by
  constructor
  · rw [P23, tensorCat_mul_val, ← mulVec_mulVec]
    exact symOn_fsh_mulVec A hA n (cab1_le n) hΔ _
  · rw [P23, (tensorCat A hA).fsh_comm_fsh (n + n + n) n n (n + n) n le_rfl le_rfl, tensorCat_mul_val,
      ← mulVec_mulVec]
    exact symOn_fsh_mulVec A hA (n + n) (cab2_le n) hΔ _

/-- `1 ⊗ f_n ⊗ f_n` fixes the vectors that are q-symmetric on cables 2 and 3. -/
theorem P23_mulVec_of_symOn {n : ℕ} {x : V K (n + n + n)} (h2 : SymOn A n (cab1_le n) x)
    (h3 : SymOn A (n + n) (cab2_le n) x) : P23 A hA n *ᵥ x = x := by
  rw [P23, tensorCat_mul_val, ← mulVec_mulVec, fsh_mulVec_of_symOn A hA (n + n) (cab2_le n) h3,
    fsh_mulVec_of_symOn A hA n (cab1_le n) h2]

/-- The weights intertwine: `w(H) P(H, G) = P(H, G) w(G)`. -/
theorem w_mul_P23 (n : ℕ) (H G : Fin (n + n + n) → Fin 2) :
    Tensor.w A (n + n + n) H * P23 A hA n H G = P23 A hA n H G * Tensor.w A (n + n + n) G :=
  (inter_iff A _).1 (inter_of_mem A hA
    ((tensorCat A hA).fsh (n + n + n) n n * (tensorCat A hA).fsh (n + n + n) (n + n) n).2) H G

/-- `x` does not change the bits of cable 1. -/
def Loc1 (n : ℕ) (x : M K (n + n + n) (n + n + n)) : Prop :=
  ∀ H G, win 0 (cab0_le n) H ≠ win 0 (cab0_le n) G → x H G = 0

omit hA in
/-- Operators that keep the cable-1 bits are closed under products. -/
theorem Loc1.mul {n : ℕ} {x y : M K (n + n + n) (n + n + n)} (hx : Loc1 n x) (hy : Loc1 n y) : Loc1 n (x * y) := by
  intro H G hHG
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun F _ => ?_
  by_cases h : win 0 (cab0_le n) H = win 0 (cab0_le n) F
  · rw [hy F G (fun h' => hHG (h.trans h')), mul_zero]
  · rw [hx H F h, zero_mul]

/-- A letter `e_q` with `q > n` does not touch cable 1. -/
theorem loc1_e (n q : ℕ) (hq : n + 1 ≤ q) (hq' : q + 1 ≤ n + n + n) : Loc1 n ((tensorCat A hA).e (n + n + n) q).1 := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [tensorCat_e_val A hA _ q' (by omega)]
  intro H G hHG
  simp only [opAt]
  rw [if_neg]
  intro hag
  apply hHG
  funext i
  exact hag _ (by have := i.isLt; simp only [winIdx]; omega)

/-- The algebra of the letters of a block after cable 1 does not touch cable 1. -/
theorem loc1_of_mem_A (n p : ℕ) (hp : n ≤ p) (hpn : p + n ≤ n + n + n) {x : (tensorCat A hA).End (n + n + n)}
    (hx : x ∈ JW.A ((tensorCat A hA).tlShift (n + n + n) p) n) : Loc1 n x.1 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    induction l with
    | nil =>
      rw [JW.word_nil]
      intro H G hHG
      show (1 : M K (n + n + n) (n + n + n)) H G = 0
      rw [Matrix.one_apply, if_neg (fun e : H = G => hHG (e ▸ rfl))]
    | cons i l ih =>
      rw [JW.word_cons, tensorCat_mul_val]
      have hi := hl i List.mem_cons_self
      exact Loc1.mul (loc1_e A hA n (p + i) (by omega) (by omega))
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

/-- A Jones–Wenzl box after cable 1 does not touch cable 1. -/
theorem loc1_fsh (n p : ℕ) (hp : n ≤ p) (hpn : p + n ≤ n + n + n) :
    Loc1 n ((tensorCat A hA).fsh (n + n + n) p n).1 :=
  loc1_of_mem_A A hA n p hp hpn (JW.f_mem_A ((tensorCat A hA).tlShift (n + n + n) p) n)

/-- `1 ⊗ f_n ⊗ f_n` does not touch cable 1. -/
theorem loc1_P23 (n : ℕ) : Loc1 n (P23 A hA n) :=
  Loc1.mul (loc1_fsh A hA n n le_rfl (by omega)) (loc1_fsh A hA n (n + n) (by omega) le_rfl)

/-- **A column of `P23` through `0…0` on cable 1 is in the span of `u_0 ⊗ u_{j₂} ⊗ u_{j₃}`**, with the coefficients
read off the leading words. -/
theorem P23_col {n : ℕ} (hΔ : ∀ k < n, JW.Δ (loopVal A) k ≠ 0) {G : Fin (n + n + n) → Fin 2}
    (hG : win 0 (cab0_le n) G = lead n 0) (H : Fin (n + n + n) → Fin 2) :
    P23 A hA n H G = ∑ j2 ∈ Finset.range (n + 1), ∑ j3 ∈ Finset.range (n + 1),
      tens3 (u A n 0) (u A n j2) (u A n j3) H * P23 A hA n (cat3 (lead n 0) (lead n j2) (lead n j3)) G := by
  by_cases hH : win 0 (cab0_le n) H = lead n 0
  · set y : V K (n + n + n) := P23 A hA n *ᵥ (fun F => if F = G then 1 else 0) with hy
    have hyF : ∀ F, y F = P23 A hA n F G := fun F => by simp [y, mulVec, dotProduct]
    obtain ⟨hy2, hy3⟩ := symOn_P23 A hA hΔ (fun F => if F = G then 1 else 0)
    rw [← hy] at hy2 hy3
    rw [← hyF H, congrFun (eq_sum_of_symOn A n (cab1_le n) hA hy2) H, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j2 _ => ?_
    have e3 := congrFun (eq_sum_of_symOn A (n + n) (cab2_le n) hA
      (SymOn.symCoeff_disjoint A n (cab1_le n) (cab2_le n) (Or.inl le_rfl) hy3 j2)) H
    simp only [place] at e3 ⊢
    rw [e3, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j3 _ => ?_
    simp only [place, symCoeff]
    have hL : setWin n (cab1_le n) (setWin (n + n) (cab2_le n) H (lead n j3)) (lead n j2) =
        cat3 (lead n 0) (lead n j2) (lead n j3) := by
      rw [← cat3_win (setWin n (cab1_le n) (setWin (n + n) (cab2_le n) H (lead n j3)) (lead n j2)),
        win_setWin_disjoint n (cab1_le n) (cab0_le n) (Or.inr (by omega)),
        win_setWin_disjoint (n + n) (cab2_le n) (cab0_le n) (Or.inr (by omega)), hH, win_setWin,
        win_setWin_disjoint n (cab1_le n) (cab2_le n) (Or.inl le_rfl), win_setWin]
    rw [hL, hyF, tens3, hH, u_zero]
    simp only [if_true, one_mul]
    ring
  · have h0 : P23 A hA n H G = 0 := loc1_P23 A hA n H G (by rw [hG]; exact hH)
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun j2 _ => Finset.sum_eq_zero fun j3 _ => ?_
    simp [tens3, u_zero, hH]

end Model

/-! ### The trace over the image of `1 ⊗ f_n ⊗ f_n` -/

/-- **The highest-weight sum** of an operator `C` on the three cables:
`Σ_{j₂, j₃ ≤ n} w(0^{n-j₂}1^{j₂}) w(0^{n-j₃}1^{j₃}) · (C (u₀ ⊗ u_{j₂} ⊗ u_{j₃}))(0ⁿ, 0^{n-j₂}1^{j₂}, 0^{n-j₃}1^{j₃})`,
the coordinate of the leading word on each cable, weighted by the pivotal weights `w` of the leading words. -/
noncomputable def hwTrace (n : ℕ) (C : M K (n + n + n) (n + n + n)) : K :=
  ∑ j2 ∈ Finset.range (n + 1), ∑ j3 ∈ Finset.range (n + 1),
    Tensor.w A n (lead n j2) * Tensor.w A n (lead n j3) *
      (C *ᵥ tens3 (u A n 0) (u A n j2) (u A n j3)) (cat3 (lead n 0) (lead n j2) (lead n j3))

omit [Field K] in
/-- Moving two finite range sums out past a `Fintype` sum. -/
theorem sum3_comm {M : Type*} [AddCommMonoid M] {α : Type*} [Fintype α] (s t : Finset ℕ) (f : α → ℕ → ℕ → M) :
    ∑ a, ∑ i ∈ s, ∑ j ∈ t, f a i j = ∑ i ∈ s, ∑ j ∈ t, ∑ a, f a i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

section Model
variable (hA : A ≠ 0)

/-- **The trace over the image.** For an operator `C` that keeps q-symmetry on the three cables, the
`(0…0, 0…0)` entry of the partial closure (over cables 2 and 3) of `C (1 ⊗ f_n ⊗ f_n)` is the highest-weight sum
`hwTrace`. -/
theorem cut_P23_eq {n : ℕ} (hΔ : ∀ k < n, JW.Δ (loopVal A) k ≠ 0) (C : (tensorCat A hA).End (n + n + n))
    (hC : ∀ x, Sym3 A x → Sym3 A (C.1 *ᵥ x)) :
    (cut (tensorCat A hA) n
      (C * ((tensorCat A hA).fsh (n + n + n) n n * (tensorCat A hA).fsh (n + n + n) (n + n) n))).1
      (lead n 0) (lead n 0) = hwTrace A n C.1 := by
  rw [cut_val]
  set P := P23 A hA n with hP
  set L : ℕ → ℕ → Fin (n + n + n) → Fin 2 := fun j2 j3 => cat3 (lead n 0) (lead n j2) (lead n j3) with hL
  set V : ℕ → ℕ → V K (n + n + n) := fun j2 j3 => C.1 *ᵥ tens3 (u A n 0) (u A n j2) (u A n j3) with hV
  set W : ℕ → ℕ → K := fun j2 j3 => Tensor.w A n (lead n j2) * Tensor.w A n (lead n j3) with hW
  -- one diagonal entry
  have key : ∀ b c, Tensor.w A n b * Tensor.w A n c *
      (C * ((tensorCat A hA).fsh (n + n + n) n n * (tensorCat A hA).fsh (n + n + n) (n + n) n)).1
        (cat3 (lead n 0) b c) (cat3 (lead n 0) b c) =
      ∑ j2 ∈ Finset.range (n + 1), ∑ j3 ∈ Finset.range (n + 1),
        W j2 j3 * (P (L j2 j3) (cat3 (lead n 0) b c) * V j2 j3 (cat3 (lead n 0) b c)) := by
    intro b c
    set G := cat3 (lead n 0) b c with hG
    have hG0 : win 0 (cab0_le n) G = lead n 0 := win_cat3_zero _ _ _
    show Tensor.w A n b * Tensor.w A n c * (C.1 * P) G G = _
    have e1 : ∑ H, C.1 G H * P H G = ∑ j2 ∈ Finset.range (n + 1), ∑ j3 ∈ Finset.range (n + 1),
        P (L j2 j3) G * V j2 j3 G := by
      calc ∑ H, C.1 G H * P H G
          = ∑ H, ∑ j2 ∈ Finset.range (n + 1), ∑ j3 ∈ Finset.range (n + 1),
              P (L j2 j3) G * (C.1 G H * tens3 (u A n 0) (u A n j2) (u A n j3) H) := by
            refine Finset.sum_congr rfl fun H _ => ?_
            rw [show P H G = _ from P23_col A hA hΔ hG0 H, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j2 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j3 _ => ?_
            ring
        _ = _ := by
            rw [sum3_comm]
            refine Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => ?_
            rw [← Finset.mul_sum]
            rfl
    rw [Matrix.mul_apply, e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j3 _ => ?_
    have hI := w_mul_P23 A hA n (L j2 j3) G
    rw [hL, hG, w_cat3, w_cat3] at hI
    have h0 := w_ne_zero A hA n (lead n 0)
    rw [← hG] at hI
    apply mul_left_cancel₀ h0
    simp only [hW]
    linear_combination (-(V j2 j3 G)) * hI
  -- the sum over cables 2, 3 of a row of `P` through `0…0` is the full row
  have hrow : ∀ j2 j3, ∑ b, ∑ c, P (L j2 j3) (cat3 (lead n 0) b c) * V j2 j3 (cat3 (lead n 0) b c) =
      V j2 j3 (L j2 j3) := by
    intro j2 j3
    have hs := hC _ (sym3_tens3 A hA n 0 j2 j3)
    have hfix : P *ᵥ V j2 j3 = V j2 j3 := P23_mulVec_of_symOn A hA hs.2.1 hs.2.2
    conv_rhs => rw [← hfix]
    rw [mulVec, dotProduct, sum_cat3]
    symm
    rw [Finset.sum_eq_single (lead n 0)]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      rw [show P (L j2 j3) (cat3 a b c) = 0 from
        loc1_P23 A hA n (L j2 j3) (cat3 a b c) (by simp only [hL, win_cat3_zero]; exact fun h => ha h.symm),
        zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [key]
  calc ∑ b, ∑ c, ∑ j2 ∈ Finset.range (n + 1), ∑ j3 ∈ Finset.range (n + 1),
        W j2 j3 * (P (L j2 j3) (cat3 (lead n 0) b c) * V j2 j3 (cat3 (lead n 0) b c))
      = ∑ b, ∑ j2 ∈ Finset.range (n + 1), ∑ j3 ∈ Finset.range (n + 1), ∑ c,
        W j2 j3 * (P (L j2 j3) (cat3 (lead n 0) b c) * V j2 j3 (cat3 (lead n 0) b c)) :=
        Finset.sum_congr rfl fun b _ => sum3_comm _ _ _
    _ = ∑ j2 ∈ Finset.range (n + 1), ∑ j3 ∈ Finset.range (n + 1), ∑ b, ∑ c,
        W j2 j3 * (P (L j2 j3) (cat3 (lead n 0) b c) * V j2 j3 (cat3 (lead n 0) b c)) := sum3_comm _ _ _
    _ = hwTrace A n C.1 := by
        refine Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => ?_
        simp_rw [← Finset.mul_sum]
        rw [hrow]

end Model

/-! ### The coloured Jones value as a highest-weight sum -/

/-- **Moving the projectors and cutting open**, in any `TLCat`: the closure with the three projectors is `c · Δ_n`,
`c` the augmentation of the (1,1)-tangle of `C (1 ⊗ f_n ⊗ f_n)`. -/
theorem tr_Pout_eq_of_decomp (T : TLCat K) {n : ℕ} (hδ : T.δ ≠ 0) (hΔ : ∀ k ≤ n, JW.Δ T.δ k ≠ 0)
    (C : T.End (n + n + n)) {c : K} (hc : cut T n (C * (Pc T n 1 * Pc T n 2)) - c • 1 ∈ JW.I (T.tl n) n) :
    T.tr (n + n + n) (T.Pout n n * C) = c * JW.Δ T.δ n := by
  have hperm : Pc T n 0 * Pc T n 1 * Pc T n 2 = Pc T n 1 * Pc T n 2 * Pc T n 0 := by
    rw [Pc_comm T n 0 1, mul_assoc, Pc_comm T n 0 2, ← mul_assoc]
  calc T.tr _ (T.Pout n n * C) = T.tr _ ((Pc T n 1 * Pc T n 2) * (Pc T n 0 * C)) := by
        rw [Pout_eq, hperm, mul_assoc (Pc T n 1 * Pc T n 2)]
    _ = T.tr _ ((Pc T n 0 * C) * (Pc T n 1 * Pc T n 2)) := tr_mul_comm T _ _
    _ = T.tr _ (T.f (n + n + n) n * (C * (Pc T n 1 * Pc T n 2))) := by rw [mul_assoc, Pc_zero]
    _ = c * JW.Δ T.δ n := by
        rw [tr_f_mul_cut, tr_f_mul_of_decomp T hδ n (fun k hk => hΔ k hk.le) hc]

section Model
variable (hA : A ≠ 0)

/-- **The closure with the three projectors is `Δ_n` times the highest-weight sum**, for any operator `C` in the
Temperley–Lieb algebra that keeps q-symmetry on the three cables. No knot hypothesis: the projector on cable 1 is
kept, and cut open by the highest-weight vector `0…0`. -/
theorem tr_Pout_eq_hw {n : ℕ} (hδ : (tensorCat A hA).δ ≠ 0) (hΔ : ∀ k ≤ n, JW.Δ (tensorCat A hA).δ k ≠ 0)
    (C : (tensorCat A hA).End (n + n + n)) (hCA : C ∈ JW.A ((tensorCat A hA).tl (n + n + n)) (n + n + n))
    (hC : ∀ x, Sym3 A x → Sym3 A (C.1 *ᵥ x)) :
    (tensorCat A hA).tr (n + n + n) ((tensorCat A hA).Pout n n * C) =
      hwTrace A n C.1 * JW.Δ (tensorCat A hA).δ n := by
  have hZ : C * (Pc (tensorCat A hA) n 1 * Pc (tensorCat A hA) n 2) ∈
      JW.A ((tensorCat A hA).tl (n + n + n)) (n + n + n) :=
    JW.A_mul_A _ hCA (JW.A_mul_A _ ((tensorCat A hA).fsh_mem_A _ n n (by omega))
      ((tensorCat A hA).fsh_mem_A _ (n + n) n le_rfl))
  obtain ⟨c, hc⟩ := JW.A_decomp ((tensorCat A hA).tl n) (cut_mem_A (tensorCat A hA) n hZ)
  rw [tr_Pout_eq_of_decomp (tensorCat A hA) hδ hΔ C hc, aug_eq_apply A hA hc]
  exact congrArg (· * _) (cut_P23_eq A hA (fun k hk => hΔ k hk.le) C hC)

/-- **The engine's coloured Jones value in the tensor model, as a highest-weight sum**, for every 3-braid word
(knot or link) at an engine-generic point:
`Engine.jones A w n = ((-1)^n A^{n²+2n})^{-writhe w} · hwTrace (cable A n w)`. -/
theorem jones_eq_hw [DecidableEq K] (n : ℕ) (hq : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint A k ≠ 0)
    (w : List ℤ) :
    Engine.jones A w n = ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) *
      hwTrace A n ((tensorCat A hA).cable A n w).1 := by
  have hδ : (tensorCat A hA).δ ≠ 0 :=
    δ_ne_of_qint A (tensorCat_δ A hA) (hq 1 le_rfl (by omega)) (hq 2 (by omega) (by omega))
  have hΔ := Δ_ne_of_qint A hA (tensorCat_δ A hA) (3 * n) (fun k h1 h2 => hq k h1 (by omega))
  rw [jones_eq_klJones_tensor A hA n hq w, TLCat.klJones,
    tr_Pout_eq_hw A hA hδ (fun k hk => hΔ k (by omega)) _ (cable_mem_A _ A n w)
      (fun x hx => sym3_cable A hA n w hx),
    mul_div_assoc, mul_div_cancel_right₀ _ (hΔ n (by omega))]

end Model

/-- **Highest-weight trace formula for `jonesPoly`.** For a 3-braid knot word `w`, at every engine-generic point
`A` of every field, `jonesPoly w n` evaluates to the framing times the highest-weight sum of the cabled braid in the
tensor model:
`jonesPoly(A) = ((-1)^n A^{n²+2n})^{-writhe w} · Σ_{j₂, j₃ ≤ n} w(lead j₂) w(lead j₃) ·
  coord_{(0ⁿ, lead j₂, lead j₃)} (cable (u₀ ⊗ u_{j₂} ⊗ u_{j₃}))`. -/
theorem jonesPoly_eval_hw (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (hA : A ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint A k ≠ 0) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPoly w n) =
      ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) * hwTrace A n ((tensorCat A hA).cable A n w).1 := by
  classical
  rw [← jones_eq_eval w hw n A hA hq, jones_eq_hw A hA n hq w]

/-- The same over `ℂ`, at a unit `z` (the form the discrete Cauchy bound `abs_coeff_le_of_expGrid` consumes). -/
theorem jonesPoly_eval_hw_complex (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (z : ℂˣ)
    (hq : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint (z : ℂ) k ≠ 0) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (jonesPoly w n) =
      ((-1) ^ n * (z : ℂ) ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) *
        hwTrace (z : ℂ) n ((tensorCat (z : ℂ) z.ne_zero).cable (z : ℂ) n w).1 := by
  have hz : Units.mk0 (z : ℂ) z.ne_zero = z := Units.mk0_val z _
  conv_lhs => rw [← hz]
  exact jonesPoly_eval_hw (z : ℂ) w hw n z.ne_zero hq

/-! ### Unimodularity at `|A| = 1` -/

/-- The pivotal weight of a bit-string has modulus `1` when `|A| = 1`. -/
theorem norm_w_eq_one {F : Type*} [NormedField F] {a : F} (ha : ‖a‖ = 1) (n : ℕ) (f : Fin n → Fin 2) :
    ‖Tensor.w a n f‖ = 1 := by
  rw [Tensor.w, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  generalize f i = b
  fin_cases b <;> simp [d, ha]

/-- The framing factor has modulus `1` when `|A| = 1`. -/
theorem norm_frame_eq_one {F : Type*} [NormedField F] {a : F} (ha : ‖a‖ = 1) (n : ℕ) (w : List ℤ) :
    ‖((-1) ^ n * a ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w)‖ = 1 := by
  simp [norm_zpow, ha]

end JonesRec.Recon.Coeff

#print axioms JonesRec.Recon.Coeff.pc_val
#print axioms JonesRec.Recon.Coeff.pcIter_val
#print axioms JonesRec.Recon.Coeff.cut_val
#print axioms JonesRec.Recon.Coeff.aug_eq_apply
#print axioms JonesRec.Recon.Coeff.sym3_cable
#print axioms JonesRec.Recon.Coeff.P23_col
#print axioms JonesRec.Recon.Coeff.cut_P23_eq
#print axioms JonesRec.Recon.Coeff.tr_Pout_eq_of_decomp
#print axioms JonesRec.Recon.Coeff.tr_Pout_eq_hw
#print axioms JonesRec.Recon.Coeff.jones_eq_hw
#print axioms JonesRec.Recon.Coeff.jonesPoly_eval_hw
#print axioms JonesRec.Recon.Coeff.jonesPoly_eval_hw_complex
#print axioms JonesRec.Recon.Coeff.norm_w_eq_one
#print axioms JonesRec.Recon.Coeff.norm_frame_eq_one
