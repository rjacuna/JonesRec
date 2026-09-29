import JonesRec.Recon.Coeff.HighestWeight
import JonesRec.TL.KLJonesM

/-!
# The `m`-strand cabled braid on q-symmetric cables in the tensor model

A step of the linear coefficient bound for a braid on `m = k + 1` strands.  `Coeff/HighestWeight.lean` works with
the three cables of a 3-braid (`cat3`, `tens3`, `Sym3`, `sym3_cable`).  This file sets up the same objects for
`k + 1` cables of `n` strands, `NS n k` strands in all (`TL/KLJonesM.lean`), in the tensor model `tensorCat A hA`.

* **Cables as coordinates.**  Strand `t` of cable `i` is strand `n i + t` (`idxM`, an equivalence
  `Fin (k + 1) × Fin n ≃ Fin (NS n k)`, `idxM_val`).  A bit-string of the strands is the same as a bit-string on
  each cable: `cabs F i` reads cable `i`, `glue g` puts `g i` on cable `i`, and the two are inverse
  (`glueEquiv`), so a sum over the strands is a sum over the cables (`sum_glue`).  Cable `i` is the window
  `n i, …, n i + n - 1` of `Coeff/Pass.lean` (`win_cab`), and replacing it is updating one cable
  (`setWin_cab`).  The pivotal weight is the product over the cables (`w_glue`).
* **Tensor products.**  `tensM v` is `v 0 ⊗ ⋯ ⊗ v k`, `F ↦ Π_i v_i (cabs F i)`.
* **q-symmetry on every cable** (`SymM`): `SymOn` on each cable window.  A tensor product of q-symmetric vectors has
  it (`symM_tensM`); every cabled letter of a valid word keeps it (`symM_crossM`: the block crossing `Xab` moves
  the q-symmetry of cable `j - 1` to cable `j` and back, `symOn_Xab_left`, `symOn_Xab_right`, and leaves the
  other cables alone, `symOn_Xab_far`), and so does the cabled braid (`symM_cableM`).
* **Several q-symmetric slots** (`eq_sum_of_symSlots`).  A function `Φ` of `k` bit-strings of length `n` that is
  q-symmetric in each slot separately is `Φ g = Σ_J (Π_p u_{J p}(g p)) · Φ(0^{n-J p} 1^{J p})_p`, the sum over
  `J : Fin k → Fin (n + 1)`: the characterisation `eq_sum_of_isSym` of `Coeff/Sym.lean`, applied slot by slot
  (induction on `k`, peeling the last slot with `Fin.snoc`).

Mathlib supplies `finProdFinEquiv`, `Fin.snoc`, `Fin.cons`, `Fin.consEquiv`, `Function.update` and the big
operators; the tensor model, the windows and `eq_sum_of_isSym` are the project's own (`TL/Tensor/*`,
`Coeff/Pass.lean`, `Coeff/Sym.lean`).

**Headlines.** `symM_cableM`, `symM_tensM`, `eq_sum_of_symSlots`, `sum_glue`, `w_glue`, `setWin_cab`,
`win_cab`.
-/

namespace JonesRec.Recon.CoeffM
open JonesRec.TLC JonesRec.TLC.Tensor JonesRec.Recon.Coeff Matrix

variable {K : Type*} [Field K] (A : K)

/-! ### Cables as coordinates -/

theorem mul_add_le_mul {n a b : ℕ} (h : a + 1 ≤ b) : n * a + n ≤ n * b :=
  calc n * a + n = n * (a + 1) := by ring
    _ ≤ n * b := Nat.mul_le_mul_left n h

/-- Cable `i` of `k + 1` cables is the window `n i, …, n i + n - 1` of the `NS n k` strands. -/
theorem cabM_le (n k : ℕ) (i : Fin (k + 1)) : n * i + n ≤ NS n k := by
  rw [NS_eq]; exact mul_add_le_mul (by omega)

/-- Strand `t` of cable `i` is strand `n i + t`. -/
def idxM (n k : ℕ) : Fin (k + 1) × Fin n ≃ Fin (NS n k) :=
  finProdFinEquiv.trans (finCongr (by rw [NS_eq]; ring))

theorem idxM_val (n k : ℕ) (i : Fin (k + 1)) (t : Fin n) : (idxM n k (i, t) : ℕ) = n * i + t := by
  simp only [idxM, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  ring

/-- The bits on cable `i`. -/
def cabs {n k : ℕ} (F : Fin (NS n k) → Fin 2) (i : Fin (k + 1)) : Fin n → Fin 2 := fun t => F (idxM n k (i, t))

/-- The bit-string with `g i` on cable `i`. -/
def glue {n k : ℕ} (g : Fin (k + 1) → Fin n → Fin 2) : Fin (NS n k) → Fin 2 :=
  fun j => g ((idxM n k).symm j).1 ((idxM n k).symm j).2

@[simp] theorem cabs_glue {n k : ℕ} (g : Fin (k + 1) → Fin n → Fin 2) : cabs (glue g) = g := by
  funext i t; simp [cabs, glue]

@[simp] theorem glue_cabs {n k : ℕ} (F : Fin (NS n k) → Fin 2) : glue (cabs F) = F := by
  funext j
  simp only [glue, cabs, Prod.mk.eta, Equiv.apply_symm_apply]

@[simp] theorem glue_idxM {n k : ℕ} (g : Fin (k + 1) → Fin n → Fin 2) (i : Fin (k + 1)) (t : Fin n) :
    glue g (idxM n k (i, t)) = g i t := by
  simp [glue]

/-- Bit-strings of the strands are bit-strings of the cables. -/
def glueEquiv (n k : ℕ) : (Fin (k + 1) → Fin n → Fin 2) ≃ (Fin (NS n k) → Fin 2) :=
  ⟨glue, cabs, cabs_glue, glue_cabs⟩

theorem glue_injective {n k : ℕ} : Function.Injective (glue : (Fin (k + 1) → Fin n → Fin 2) → _) :=
  (glueEquiv n k).injective

/-- A sum over the bit-strings of the strands is a sum over the bit-strings of the cables. -/
theorem sum_glue {M : Type*} [AddCommMonoid M] {n k : ℕ} (f : (Fin (NS n k) → Fin 2) → M) :
    ∑ F, f F = ∑ g, f (glue g) :=
  ((glueEquiv n k).sum_comp f).symm

/-- A sum over `Fin (k + 1) → α` is a sum over the first value and the rest. -/
theorem sum_cons {M : Type*} [AddCommMonoid M] {α : Type*} [Fintype α] {k : ℕ} (f : (Fin (k + 1) → α) → M) :
    ∑ g, f g = ∑ a, ∑ g' : Fin k → α, f (Fin.cons a g') := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The strand `n i + t` lies in cable `i` … -/
theorem idxM_mem (n k : ℕ) (i : Fin (k + 1)) (t : Fin n) :
    n * (i : ℕ) ≤ (idxM n k (i, t) : ℕ) ∧ (idxM n k (i, t) : ℕ) < n * i + n := by
  rw [idxM_val]; omega

/-- … and in no other cable. -/
theorem idxM_not_mem (n k : ℕ) {i i' : Fin (k + 1)} (hi : i' ≠ i) (t : Fin n) :
    ¬ (n * (i : ℕ) ≤ (idxM n k (i', t) : ℕ) ∧ (idxM n k (i', t) : ℕ) < n * i + n) := by
  rw [idxM_val]
  have ht := t.isLt
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h
  · have := mul_add_le_mul (n := n) (show (i' : ℕ) + 1 ≤ i by omega); omega
  · have := mul_add_le_mul (n := n) (show (i : ℕ) + 1 ≤ i' by omega); omega

/-- The window of cable `i` is the cable. -/
theorem win_cab {n k : ℕ} (i : Fin (k + 1)) (F : Fin (NS n k) → Fin 2) :
    win (n * i) (cabM_le n k i) F = cabs F i := by
  funext t
  simp only [win, cabs]
  congr 1
  ext
  simp only [winIdx, idxM_val]

/-- Replacing the window of cable `i` is updating cable `i`. -/
theorem setWin_cab {n k : ℕ} (i : Fin (k + 1)) (F : Fin (NS n k) → Fin 2) (b : Fin n → Fin 2) :
    setWin (n * i) (cabM_le n k i) F b = glue (Function.update (cabs F) i b) := by
  rw [← glue_cabs (setWin (n * i) (cabM_le n k i) F b)]
  congr 1
  funext i' t
  simp only [cabs, setWin]
  by_cases hi : i' = i
  · subst hi
    rw [dif_pos (idxM_mem n k i' t), Function.update_self]
    congr 1; ext; simp only [idxM_val]; omega
  · rw [dif_neg (idxM_not_mem n k hi t), Function.update_of_ne hi]
    rfl

/-- Two bit-strings that agree off cable `i` agree on every other cable. -/
theorem cabs_eq_of_agree {n k : ℕ} {i i' : Fin (k + 1)} (hi : i' ≠ i) {F G : Fin (NS n k) → Fin 2}
    (h : Agree (n * i) n F G) : cabs F i' = cabs G i' :=
  funext fun t => h _ (idxM_not_mem n k hi t)

/-- The pivotal weight of a bit-string is the product of the weights of its cables. -/
theorem w_glue {n k : ℕ} (g : Fin (k + 1) → Fin n → Fin 2) :
    Tensor.w A (NS n k) (glue g) = ∏ i, Tensor.w A n (g i) := by
  simp only [Tensor.w]
  rw [← (idxM n k).prod_comp, Fintype.prod_prod_type]
  simp

/-! ### Tensor products and q-symmetry on every cable -/

/-- `v 0 ⊗ v 1 ⊗ ⋯ ⊗ v k` on the `k + 1` cables. -/
def tensM {n k : ℕ} (v : Fin (k + 1) → V K n) : V K (NS n k) := fun F => ∏ i, v i (cabs F i)

@[simp] theorem tensM_glue {n k : ℕ} (v : Fin (k + 1) → V K n) (g : Fin (k + 1) → Fin n → Fin 2) :
    tensM v (glue g) = ∏ i, v i (g i) := by
  simp [tensM]

/-- `x` is q-symmetric on every cable. -/
def SymM {n k : ℕ} (x : V K (NS n k)) : Prop := ∀ i : Fin (k + 1), SymOn A (n * i) (cabM_le n k i) x

/-- A tensor product of q-symmetric vectors is q-symmetric on every cable. -/
theorem symM_tensM {n k : ℕ} {v : Fin (k + 1) → V K n} (hv : ∀ i, IsSym A (v i)) : SymM A (tensM v) := by
  intro i
  have e : tensM v = place (n * i) (cabM_le n k i)
      (fun F => ∏ i' ∈ Finset.univ.erase i, v i' (cabs F i')) (v i) := by
    funext F
    simp only [tensM, place, win_cab]
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [e]
  refine symOn_place A (n * i) (cabM_le n k i) (fun F G hFG => ?_) (hv i)
  refine Finset.prod_congr rfl fun i' hi' => ?_
  rw [cabs_eq_of_agree (Finset.ne_of_mem_erase hi') hFG]

section Model
variable (hA : A ≠ 0)

/-- **A cabled letter keeps q-symmetry on every cable**: the crossing of cables `j - 1`, `j` exchanges their
q-symmetry and does not touch the others. -/
theorem symM_crossM (n k : ℕ) (l : ℤ) (hl : 1 ≤ l.natAbs ∧ l.natAbs ≤ k) {x : V K (NS n k)} (hx : SymM A x) :
    SymM A (((tensorCat A hA).crossM A n k l).1 *ᵥ x) := by
  have hB : (if 0 < l then A else A⁻¹) ≠ 0 := by split_ifs <;> simp [hA]
  have hδ : TLCat.HδB (tensorCat A hA) (if 0 < l then A else A⁻¹) := by
    split_ifs
    · exact tensorCat_HδB A hA
    · exact tensorCat_HδB_inv A hA
  unfold TLCat.crossM
  generalize (if 0 < l then A else A⁻¹) = B at hB hδ
  obtain ⟨j, hj⟩ : ∃ j, l.natAbs = j + 1 := ⟨l.natAbs - 1, by omega⟩
  rw [hj, Nat.add_sub_cancel]
  have hjk : j + 1 ≤ k := by omega
  have hN : n * j + n + n ≤ NS n k := by
    have := cabM_le n k ⟨j + 1, by omega⟩
    simp only at this
    have e : n * (j + 1) = n * j + n := by ring
    omega
  intro i
  obtain ⟨i, hi⟩ := i
  by_cases h1 : i = j
  · subst h1
    have hx' := hx ⟨i + 1, by omega⟩
    exact SymOn.congr_p A rfl (symOn_Xab_right A hA hB hδ (k := n * i) (a := n) (b := n) hN (by omega)
      (SymOn.congr_p A (by simp only; ring) hx'))
  by_cases h2 : i = j + 1
  · subst h2
    have hx' := hx ⟨j, by omega⟩
    exact SymOn.congr_p A (by simp only; ring)
      (symOn_Xab_left A hA hB hδ (k := n * j) (a := n) (b := n) hN (by omega) (by omega) hx')
  · refine symOn_Xab_far A hA (cabM_le n k ⟨i, hi⟩) ?_ (hx ⟨i, hi⟩)
    rcases Nat.lt_or_gt_of_ne h1 with h | h
    · left; exact mul_add_le_mul h
    · right
      have := mul_add_le_mul (n := n) (show j + 1 + 1 ≤ i by omega)
      have e : n * (j + 1) = n * j + n := by ring
      simp only; omega

/-- **The cabled braid keeps q-symmetry on every cable.** -/
theorem symM_cableM (n k : ℕ) : ∀ (w : List ℤ), TLC.Valid k w → ∀ {x : V K (NS n k)}, SymM A x →
    SymM A (((tensorCat A hA).cableM A n k w).1 *ᵥ x)
  | [], _, x, hx => by
    show SymM A ((1 : M K (NS n k) (NS n k)) *ᵥ x)
    rw [one_mulVec]; exact hx
  | l :: w, hv, x, hx => by
    show SymM A (((tensorCat A hA).cableM A n k w * (tensorCat A hA).crossM A n k l).1 *ᵥ x)
    rw [tensorCat_mul_val, ← mulVec_mulVec]
    exact symM_cableM n k w hv.tail (symM_crossM A hA n k l hv.head hx)

end Model

/-! ### Several q-symmetric slots -/

/-- `Φ` is q-symmetric in each of its `k` slots separately. -/
def SymSlots {n k : ℕ} (Φ : (Fin k → Fin n → Fin 2) → K) : Prop :=
  ∀ (i : Fin k) (g : Fin k → Fin n → Fin 2), IsSym A (fun b => Φ (Function.update g i b))

/-- **A function q-symmetric in each of `k` slots** is determined by its values on the leading words:
`Φ g = Σ_J (Π_p u_{J p}(g p)) · Φ(p ↦ 0^{n - J p} 1^{J p})`. -/
theorem eq_sum_of_symSlots (hA : A ≠ 0) {n : ℕ} : ∀ {k : ℕ} (Φ : (Fin k → Fin n → Fin 2) → K),
    SymSlots A Φ → ∀ g, Φ g = ∑ J : Fin k → Fin (n + 1), (∏ p, u A n (J p) (g p)) * Φ (fun p => lead n (J p))
  | 0, Φ, _, g => by
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact congrArg Φ (Subsingleton.elim _ _)
  | k + 1, Φ, hΦ, g => by
    obtain ⟨g', b, rfl⟩ : ∃ g' b, g = Fin.snoc g' b := ⟨Fin.init g, g (Fin.last k), (Fin.snoc_init_self g).symm⟩
    -- the last slot
    have hlast : IsSym A (fun b => Φ (Fin.snoc g' b)) := by
      have := hΦ (Fin.last k) (Fin.snoc g' b)
      simpa only [Fin.update_snoc_last] using this
    have e1 := congrFun (eq_sum_of_isSym A hA _ hlast) b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e1
    -- the other slots, for each leading word on the last one
    have hrest : ∀ j, SymSlots A (fun g'' : Fin k → Fin n → Fin 2 => Φ (Fin.snoc g'' (lead n j))) := by
      intro j i g''
      have := hΦ i.castSucc (Fin.snoc g'' (lead n j))
      simpa only [← Fin.snoc_update] using this
    rw [e1, Finset.sum_range, sum_snoc]
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eq_sum_of_symSlots hA _ (hrest j) g', Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    have e2 : (fun p => lead n ((Fin.snoc J j : Fin (k + 1) → Fin (n + 1)) p)) =
        Fin.snoc (fun p => lead n (J p)) (lead n j) := by
      funext p
      induction p using Fin.lastCases with
      | last => simp
      | cast p => simp
    rw [e2]
    ring

end JonesRec.Recon.CoeffM

#print axioms JonesRec.Recon.CoeffM.sum_glue
#print axioms JonesRec.Recon.CoeffM.w_glue
#print axioms JonesRec.Recon.CoeffM.setWin_cab
#print axioms JonesRec.Recon.CoeffM.symM_tensM
#print axioms JonesRec.Recon.CoeffM.symM_crossM
#print axioms JonesRec.Recon.CoeffM.symM_cableM
#print axioms JonesRec.Recon.CoeffM.eq_sum_of_symSlots
