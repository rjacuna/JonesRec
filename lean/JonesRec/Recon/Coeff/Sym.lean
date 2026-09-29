import JonesRec.Recon.Coeff.Pass

/-!
# The q-symmetric subspace in the tensor model

A step of the linear coefficient bound.  In the tensor model `tensorCat A hA` (strands are factors of `K²`,
`TL/Tensor/Basic.lean`), a vector on `m` strands is **q-symmetric** (`IsSym`) when the cap–cup `e` on every pair of
adjacent strands kills it; on a window `p, …, p + m - 1` of `N` strands this is `SymOn`.  The q-symmetric vectors
are the image of the Jones–Wenzl box of the window, and they have the basis `u_j` (`u n j` of `Coeff/Pass.lean`),
with the coordinates read off the leading words `0^{m-j} 1^j` (`lead m j`).

* **Caps kill `u_j`** (`capP_mulVec_u`): the cap at any position sends `u_j` to `0`; hence `isSym_u`.
* **The closed form** (`u_apply`): `u_j = Σ_{weight w = j} A^{2 · invs w} e_w`, with `weight` the number of `1`s
  and `invs` the number of pairs `1` before `0`; so `u_j` lives on the words of weight `j`
  (`weight_eq_of_u_ne_zero`), its entries there have modulus `1` when `|A| = 1` (`norm_u_apply`), and there are
  `C(n, j)` such words (`card_weight_eq`).
* **Characterisation** (`isSym_iff`): `v` is q-symmetric iff `v = Σ_{j ≤ n} v(0^{n-j} 1^j) · u_j`; the
  coordinates are unique (`u_lead`: `u_i (0^{n-j} 1^j) = δ_{ij}`, `coeff_eq_of_eq_sum`).  The proof peels the last
  strand: the part of `v` ending in `c` is q-symmetric on the first `n` strands (`IsSym.slice`), and the cap
  relation `v(…10) = A² v(…01)` on the last two strands (`IsSym.last`) moves the final `0` of `0^{n-j} 1^j 0` to the
  front at the cost `A^{2j}` (`IsSym.bubble`).
* **On a window** (`symOn_iff`): `x` is q-symmetric on `p, …, p + m - 1` iff `x = Σ_{j ≤ m} φ_j ⊗ u_j` there
  (`place`) with coefficients `φ_j` independent of the window (`OffWin`); the canonical ones are
  `symCoeff x j = (f ↦ x (f with 0^{m-j} 1^j on the window))` (`eq_sum_of_symOn`).  They stay q-symmetric on every
  disjoint window (`SymOn.symCoeff_disjoint`) and stay independent of any other window (`offWin_symCoeff_of`), so
  the factorisation iterates over the three blocks of a cabled word.  Window bookkeeping: `restr` (the window
  factor in a context), `symOn_iff_restr`, `opAt_mulVec_apply`, and the `setWin` calculus for nested and disjoint
  windows.
* **Jones–Wenzl boxes** (`symOn_iff_tensorCat`: `SymOn` is being killed by the letters `e_{p+1}, …, e_{p+m-1}` of
  `tensorCat`): the box `fsh N p m` is the identity on q-symmetric vectors (`fsh_mulVec_of_symOn`, from
  `f = 1 + ` words in the letters, `JW.f_sub_one_mem`, with no hypothesis on the loop values), its image is
  q-symmetric (`symOn_fsh_mulVec`, from `e_i f = 0`, given `JW.Good`), and so it fixes exactly the q-symmetric
  vectors (`fsh_mulVec_eq_self_iff`).
* **Cabled crossings preserve the blocks** (`symOn_Xab_left`, `symOn_Xab_right`): `Xab B N k a b` carries
  q-symmetry of the `a`-block `k, …` to the moved block `k + b, …`, and of the `b`-block `k + a, …` to `k, …`,
  for `B = A` or `B = A⁻¹` (`tensorCat_HδB`, `tensorCat_HδB_inv`), from `Xab_e_left`, `Xab_e_right` of
  `TL/Braid.lean`.

Mathlib supplies the matrices, `Fin.snoc`, `Fin.sum_univ_castSucc`, `Finset.sum_range_succ` and
`Submodule.span_induction`; `TL/Tensor/Basic.lean` supplies `capP`, `wrM` and `sum_snoc`, `JonesWenzl.lean` the
ideal `JW.I` and `JW.e_mul_f`, and `Coeff/Pass.lean` the windows `opAt`, `setWin`, `place`, `OffWin` and the
identification `tensorCat_e_val`.

**Headlines.** `capP_mulVec_u`, `isSym_u`, `u_apply`, `card_weight_eq`, `norm_u_apply`, `isSym_iff`,
`coeff_eq_of_eq_sum`, `symOn_iff`, `eq_sum_of_symOn`, `SymOn.symCoeff_disjoint`, `symOn_iff_tensorCat`,
`fsh_mulVec_of_symOn`, `symOn_fsh_mulVec`, `fsh_mulVec_eq_self_iff`, `symOn_Xab_left`, `symOn_Xab_right`.
-/

namespace JonesRec.Recon.Coeff
open JonesRec.TLC.Tensor Matrix

variable {K : Type*} [Field K] (A : K)

/-! ### The vectors `u_j` on their leading words -/

/-- `u_j = 0` above the number of strands. -/
theorem u_eq_zero_of_lt : ∀ {n j : ℕ}, n < j → u A n j = 0
  | 0, j, h => by funext g; simp [u, show j ≠ 0 by omega]
  | n + 1, j, h => by
    rw [u_succ, u_eq_zero_of_lt (by omega : n < j), if_neg (by omega), u_eq_zero_of_lt (by omega : n < j - 1),
      tens_zero, tens_zero, smul_zero, zero_add]

/-- The leading word `0^{n-j} 1^j` of weight `j` on `n` strands (all ones when `j ≥ n`). -/
def lead (n j : ℕ) : Fin n → Fin 2 := fun i => if n ≤ (i : ℕ) + j then 1 else 0

theorem lead_succ_zero (n : ℕ) : lead (n + 1) 0 = Fin.snoc (lead n 0) (0 : Fin 2) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [lead]
  | cast i =>
    have := i.isLt
    simp only [lead, Fin.snoc_castSucc, Fin.val_castSucc]
    rw [if_neg (by omega), if_neg (by omega)]

theorem lead_succ_succ (n j : ℕ) : lead (n + 1) (j + 1) = Fin.snoc (lead n j) (1 : Fin 2) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [lead]
  | cast i =>
    simp only [lead, Fin.snoc_castSucc, Fin.val_castSucc]
    by_cases h : n ≤ (i : ℕ) + j
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]

/-- `u_i` takes the value `δ_{ij}` on the leading word of weight `j`. -/
theorem u_lead : ∀ (n i j : ℕ), j ≤ n → u A n i (lead n j) = if i = j then 1 else 0
  | 0, i, j, hj => by rw [show j = 0 by omega]; rfl
  | n + 1, i, 0, _ => by
    rw [lead_succ_zero, u_succ_snoc, u_lead n i 0 (by omega)]
    rcases i with _ | i <;> simp
  | n + 1, i, j + 1, hj => by
    rw [lead_succ_succ, u_succ_snoc]
    rcases i with _ | i
    · simp
    · simp [u_lead n i j (by omega)]

/-! ### Caps kill `u_j` -/

theorem capEnd_mulVec_u (hA : A ≠ 0) (n j : ℕ) : capEnd A n *ᵥ u A (n + 2) j = 0 := by
  funext g
  rw [capEnd_mulVec]
  rcases j with _ | j
  · simp [u_succ_snoc, C]
  · simp [Fin.sum_univ_two, u_succ_snoc, C]
    field_simp
    ring

/-- **Caps kill `u_j`:** the cap at any position of `n + 2` strands sends `u_j` to `0`. -/
theorem capP_mulVec_u (hA : A ≠ 0) : ∀ (n i j : ℕ), capP A n i *ᵥ u A (n + 2) j = 0
  | 0, i, j => capEnd_mulVec_u A hA 0 j
  | n + 1, i, j => by
    by_cases hi : i ≤ n
    · rw [capP_succ_of_le A n i hi, u_succ, mulVec_add, mulVec_smul, wrM_mulVec_tens, capP_mulVec_u hA n i j,
        tens_zero, smul_zero, zero_add]
      split_ifs
      · exact mulVec_zero _
      · rw [wrM_mulVec_tens, capP_mulVec_u hA n i (j - 1), tens_zero]
    · rw [capP_of_ge A (n + 1) i (by omega)]
      exact capEnd_mulVec_u A hA (n + 1) j

/-! ### The q-symmetric subspace -/

/-- `v` on `m` strands is **q-symmetric**: the cap–cup `e` on every pair of adjacent strands kills it. -/
def IsSym {m : ℕ} (v : V K m) : Prop := ∀ i (h : i + 2 ≤ m), opAt i h (eLast A 0) *ᵥ v = 0

/-- Each `u_j` is q-symmetric. -/
theorem isSym_u (hA : A ≠ 0) (m j : ℕ) : IsSym A (u A m j) := by
  intro i h
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [← cupP_mul_capP A i n (by omega), ← mulVec_mulVec, capP_mulVec_u A hA, mulVec_zero]

theorem IsSym.zero (m : ℕ) : IsSym A (0 : V K m) := fun _ _ => mulVec_zero _

theorem IsSym.add {m : ℕ} {v w : V K m} (hv : IsSym A v) (hw : IsSym A w) : IsSym A (v + w) := by
  intro i h; rw [mulVec_add, hv i h, hw i h, add_zero]

theorem IsSym.smul {m : ℕ} (c : K) {v : V K m} (hv : IsSym A v) : IsSym A (c • v) := by
  intro i h; rw [mulVec_smul, hv i h, smul_zero]

theorem IsSym.sum {m : ℕ} {ι : Type*} (s : Finset ι) (c : ι → K) (v : ι → V K m) (hv : ∀ i ∈ s, IsSym A (v i)) :
    IsSym A (∑ i ∈ s, c i • v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSym.zero A m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsSym.smul A _ (hv a (Finset.mem_insert_self a s))).add A
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))

/-- The part of `v` whose last strand is `c`. -/
def lastSlice {n : ℕ} (c : Fin 2) (v : V K (n + 1)) : V K n := fun g => v (Fin.snoc g c)

theorem wrM_mulVec_snoc {n m : ℕ} (x : M K n m) (v : V K (n + 1)) (g : Fin m → Fin 2) (c : Fin 2) :
    (wrM x *ᵥ v) (Fin.snoc g c) = (x *ᵥ lastSlice c v) g := by
  simp only [mulVec, dotProduct, sum_snoc (α := Fin 2), wrM_snoc, lastSlice]
  simp [ite_mul, Finset.sum_ite_eq]

theorem IsSym.slice {n : ℕ} {v : V K (n + 1)} (hv : IsSym A v) (c : Fin 2) : IsSym A (lastSlice c v) := by
  intro i h
  funext g
  have := congrFun (hv i (by omega)) (Fin.snoc g c)
  rwa [← wrM_opAt i h (by omega), wrM_mulVec_snoc] at this

/-- The cap relation on the last two strands: `v (g 1 0) = A² v (g 0 1)`. -/
theorem IsSym.last {m : ℕ} {v : V K (m + 2)} (hA : A ≠ 0) (hv : IsSym A v) (g : Fin m → Fin 2) :
    v (Fin.snoc (Fin.snoc g 1) 0) = A ^ 2 * v (Fin.snoc (Fin.snoc g 0) 1) := by
  have := congrFun (hv m (le_refl _)) (Fin.snoc (Fin.snoc g 0) 1)
  rw [← eLast_eq_opAt A m, eLast_mulVec_snoc] at this
  simp [Fin.sum_univ_two, U, C, hA] at this
  field_simp at this
  linear_combination this

/-- A combination of the `u_j` has coordinate `c i` on the leading word of weight `i`. -/
theorem sum_u_lead {n : ℕ} (c : ℕ → K) {i : ℕ} (hi : i ≤ n) :
    (∑ j ∈ Finset.range (n + 1), c j • u A n j) (lead n i) = c i := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, u_lead A n _ i hi, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) i, if_pos (Finset.mem_range.2 (by omega))]

/-- The bubble step: moving the last `0` of `0^{m-j} 1^{j+1} 0` to the front costs `A^{2(j+1)}`, given the
decomposition of the part ending in `1`. -/
theorem IsSym.bubble (hA : A ≠ 0) {m : ℕ} {v : V K (m + 2)} (hv : IsSym A v)
    (h1 : lastSlice 1 v = ∑ i ∈ Finset.range (m + 2), lastSlice 1 v (lead (m + 1) i) • u A (m + 1) i) {j : ℕ} (hj : j ≤ m) :
    v (Fin.snoc (lead (m + 1) (j + 1)) 0) = A ^ (2 * (j + 1)) * v (lead (m + 2) (j + 1)) := by
  rw [lead_succ_succ, hv.last A hA, lead_succ_succ]
  have := congrFun h1 (Fin.snoc (lead m j) 0)
  rw [Finset.sum_apply] at this
  simp only [Pi.smul_apply, smul_eq_mul, u_succ_snoc, if_true, zero_ne_one, if_false, ite_self,
    add_zero, u_lead A m _ j hj, mul_ite, mul_one, mul_zero] at this
  rw [Finset.sum_ite_eq' (Finset.range (m + 2)) j, if_pos (Finset.mem_range.2 (by omega))] at this
  simp only [lastSlice] at this
  rw [this]
  ring

/-- **The q-symmetric subspace is spanned by the `u_j`:** a vector killed by every adjacent cap–cup is
`Σ_{j ≤ n} v(0^{n-j} 1^j) · u_j`. (The proof peels the last strand; the cap relation `v(…10) = A² v(…01)` on the
last two strands moves the final `0` of `0^{n-j} 1^j 0` to the front.) -/
theorem eq_sum_of_isSym (hA : A ≠ 0) : ∀ {n : ℕ} (v : V K n), IsSym A v →
    v = ∑ j ∈ Finset.range (n + 1), v (lead n j) • u A n j
  | 0, v, _ => by
    funext g
    simp [u, Subsingleton.elim g (lead 0 0)]
  | n + 1, v, hv => by
    have ih := fun c => eq_sum_of_isSym hA (lastSlice c v) (hv.slice A c)
    have key : ∀ j ≤ n, v (Fin.snoc (lead n j) 0) = A ^ (2 * j) * v (lead (n + 1) j) := by
      intro j hj
      rcases j with _ | j
      · rw [lead_succ_zero]; ring
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact hv.bubble A hA (ih 1) (by omega)
    funext f
    obtain ⟨g, c, rfl⟩ : ∃ g c, f = Fin.snoc g c := ⟨_, _, (Fin.snoc_init_self f).symm⟩
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, u_succ_snoc]
    fin_cases c
    · have h0 := congrFun (ih 0) g
      rw [Finset.sum_apply] at h0
      simp only [lastSlice, Pi.smul_apply, smul_eq_mul] at h0
      simp only [Fin.zero_eta, Fin.isValue, if_true, zero_ne_one, if_false, ite_self, add_zero]
      rw [show (Fin.snoc g 0 : Fin (n + 1) → Fin 2) = Fin.snoc g (0 : Fin 2) from rfl, h0,
        Finset.sum_range_succ _ (n + 1), u_eq_zero_of_lt A (by omega : n < n + 1)]
      simp only [Pi.zero_apply, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [key j (by simpa [Nat.lt_succ_iff] using hj)]
      ring
    · have h1 := congrFun (ih 1) g
      rw [Finset.sum_apply] at h1
      simp only [lastSlice, Pi.smul_apply, smul_eq_mul] at h1
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false, mul_zero, zero_add, if_true]
      rw [h1, Finset.sum_range_succ' _ (n + 1)]
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, lead_succ_succ, if_true, mul_zero, add_zero]

/-- **Characterisation of the q-symmetric subspace:** `v` is killed by every adjacent cap–cup iff it is the
combination `Σ_{j ≤ n} v(0^{n-j} 1^j) · u_j`. -/
theorem isSym_iff (hA : A ≠ 0) {n : ℕ} (v : V K n) :
    IsSym A v ↔ v = ∑ j ∈ Finset.range (n + 1), v (lead n j) • u A n j :=
  ⟨eq_sum_of_isSym A hA v, fun h => h ▸ IsSym.sum A _ _ _ fun j _ => isSym_u A hA n j⟩

/-- The coordinates of a q-symmetric vector in the `u_j` are unique. -/
theorem coeff_eq_of_eq_sum {n : ℕ} {v : V K n} {c : ℕ → K} (h : v = ∑ j ∈ Finset.range (n + 1), c j • u A n j)
    {i : ℕ} (hi : i ≤ n) : c i = v (lead n i) := by
  rw [h, sum_u_lead A c hi]

/-! ### The closed form of `u_j` -/

/-- The weight of a bit-string: its number of `1`s. -/
def weight {n : ℕ} (f : Fin n → Fin 2) : ℕ := ∑ i, if f i = 1 then 1 else 0

/-- The inversions of a bit-string: the pairs of positions `a < b` with `1` at `a` and `0` at `b`. -/
def invs {n : ℕ} (f : Fin n → Fin 2) : ℕ := ∑ b, ∑ a, if a < b ∧ f a = 1 ∧ f b = 0 then 1 else 0

theorem weight_snoc {n : ℕ} (g : Fin n → Fin 2) (c : Fin 2) :
    weight (Fin.snoc g c : Fin (n + 1) → Fin 2) = weight g + if c = 1 then 1 else 0 := by
  simp only [weight, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

theorem invs_snoc {n : ℕ} (g : Fin n → Fin 2) (c : Fin 2) :
    invs (Fin.snoc g c : Fin (n + 1) → Fin 2) = invs g + if c = 0 then weight g else 0 := by
  simp only [invs, weight, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_castSucc_iff,
    Fin.castSucc_lt_last, lt_self_iff_false, false_and, if_false, add_zero, true_and,
    (Fin.castSucc_lt_last _).not_gt]
  congr 1
  split_ifs with hc <;> simp [hc]

/-- **The closed form of `u_j`:** `u_j = Σ_{weight w = j} A^{2 · invs w} e_w`. -/
theorem u_apply : ∀ (n j : ℕ) (f : Fin n → Fin 2), u A n j f = if weight f = j then A ^ (2 * invs f) else 0
  | 0, j, f => by
    simp only [u, weight, invs, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, pow_zero]
    by_cases hj : j = 0 <;> simp [hj, eq_comm]
  | n + 1, j, f => by
    obtain ⟨g, c, rfl⟩ : ∃ g c, f = Fin.snoc g c := ⟨_, _, (Fin.snoc_init_self f).symm⟩
    rw [u_succ_snoc, weight_snoc, invs_snoc, u_apply n j g]
    fin_cases c
    · simp only [Fin.zero_eta, Fin.isValue, if_true, zero_ne_one, if_false, add_zero, ite_self]
      by_cases hg : weight g = j
      · subst hg; rw [if_pos rfl, if_pos rfl, ← pow_add]; ring_nf
      · rw [if_neg hg, if_neg hg, mul_zero]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false, mul_zero, zero_add, if_true, add_zero, u_apply n]
      by_cases hj : j = 0
      · simp [hj]
      · rw [if_neg hj]
        by_cases hg : weight g = j - 1
        · rw [if_pos hg, if_pos (by omega)]
        · rw [if_neg hg, if_neg (by omega)]

/-- `u_j` is supported on the bit-strings of weight `j`. -/
theorem weight_eq_of_u_ne_zero {n j : ℕ} {f : Fin n → Fin 2} (h : u A n j f ≠ 0) : weight f = j := by
  rw [u_apply] at h
  by_contra hf
  exact h (if_neg hf)

/-- On the unit circle the entries of `u_j` have modulus `1` on its support. -/
theorem norm_u_apply {F : Type*} [NormedField F] (a : F) (ha : ‖a‖ = 1) (n j : ℕ) (f : Fin n → Fin 2) :
    ‖u a n j f‖ = if weight f = j then 1 else 0 := by
  rw [u_apply]
  split_ifs <;> simp [ha]

/-- There are `C(n, j)` bit-strings of weight `j`. -/
theorem card_weight_eq : ∀ (n j : ℕ),
    (Finset.univ.filter fun f : Fin n → Fin 2 => weight f = j).card = n.choose j
  | 0, j => by
    rcases j with _ | j
    · rfl
    · simp [weight]
  | n + 1, j => by
    rw [Finset.card_filter, sum_snoc]
    simp only [weight_snoc, Fin.sum_univ_two, Fin.isValue, zero_ne_one, if_false, add_zero, if_true]
    rw [Finset.sum_add_distrib, ← Finset.card_filter, card_weight_eq n j]
    rcases j with _ | j
    · simp
    · rw [show (∑ x : Fin n → Fin 2, if weight x + 1 = j + 1 then 1 else 0) =
          (Finset.univ.filter fun f : Fin n → Fin 2 => weight f = j).card by
            rw [Finset.card_filter]; simp, card_weight_eq n j, Nat.choose_succ_succ', add_comm]

/-! ### A q-symmetric window of a larger space -/

section Block
variable {N : ℕ} (p : ℕ) {m : ℕ} (h : p + m ≤ N)

/-- The window factor of `x` in the context `f`: `g ↦ x (f with its window bits replaced by g)`. -/
def restr (f : Fin N → Fin 2) (x : V K N) : V K m := fun g => x (setWin p h f g)

/-- `x` is **q-symmetric on the window** `p, …, p + m - 1`: killed by `e` on every adjacent pair of the window. -/
def SymOn (x : V K N) : Prop :=
  ∀ i (hi : i + 2 ≤ m), opAt (p + i) (show p + i + 2 ≤ N by omega) (eLast A 0) *ᵥ x = 0

omit [Field K] in
@[simp] theorem setWin_setWin (f : Fin N → Fin 2) (g g' : Fin m → Fin 2) :
    setWin p h (setWin p h f g) g' = setWin p h f g' := by
  funext t; simp only [setWin]; split_ifs <;> rfl

omit [Field K] in
theorem setWin_eq_of_agree {f f' : Fin N → Fin 2} (hff : Agree p m f f') (g : Fin m → Fin 2) :
    setWin p h f g = setWin p h f' g := by
  funext t; simp only [setWin]; split_ifs with ht
  · rfl
  · exact hff t ht

omit [Field K] in
/-- A sub-window of a window, read after a window replacement. -/
theorem win_setWin_inner {i k : ℕ} (hi : i + k ≤ m) (h1 : p + i + k ≤ N) (f : Fin N → Fin 2) (g : Fin m → Fin 2) :
    win (p + i) h1 (setWin p h f g) = win i hi g := by
  funext t
  simp only [win, winIdx, setWin]
  rw [dif_pos (by omega)]
  congr 1; ext; simp; omega

omit [Field K] in
theorem setWin_setWin_inner {i k : ℕ} (hi : i + k ≤ m) (h1 : p + i + k ≤ N) (f : Fin N → Fin 2)
    (g : Fin m → Fin 2) (g' : Fin k → Fin 2) :
    setWin (p + i) h1 (setWin p h f g) g' = setWin p h f (setWin i hi g g') := by
  funext t
  simp only [setWin]
  by_cases h2 : p + i ≤ (t : ℕ) ∧ (t : ℕ) < p + i + k
  · rw [dif_pos h2, dif_pos (by omega), dif_pos (by omega)]
    congr 1; ext; simp; omega
  · rw [dif_neg h2]
    by_cases h3 : p ≤ (t : ℕ) ∧ (t : ℕ) < p + m
    · rw [dif_pos h3, dif_pos h3, dif_neg (by omega)]
    · rw [dif_neg h3, dif_neg h3]

omit [Field K] in
/-- A window disjoint from the replaced one is unchanged. -/
theorem win_setWin_disjoint {r k : ℕ} (hr : r + k ≤ N) (hd : p + m ≤ r ∨ r + k ≤ p) (f : Fin N → Fin 2)
    (g : Fin m → Fin 2) : win r hr (setWin p h f g) = win r hr f := by
  funext t
  simp only [win, winIdx, setWin]
  rw [dif_neg (by omega)]

omit [Field K] in
/-- Replacements on disjoint windows commute. -/
theorem setWin_comm {r k : ℕ} (hr : r + k ≤ N) (hd : p + m ≤ r ∨ r + k ≤ p) (f : Fin N → Fin 2)
    (g : Fin m → Fin 2) (g' : Fin k → Fin 2) :
    setWin r hr (setWin p h f g) g' = setWin p h (setWin r hr f g') g := by
  funext t
  simp only [setWin]
  by_cases h2 : r ≤ (t : ℕ) ∧ (t : ℕ) < r + k
  · rw [dif_pos h2, dif_neg (by omega), dif_pos h2]
  · rw [dif_neg h2]
    by_cases h3 : p ≤ (t : ℕ) ∧ (t : ℕ) < p + m
    · rw [dif_pos h3, dif_pos h3]
    · rw [dif_neg h3, dif_neg h3, dif_neg h2]

/-- An operator on a window, entrywise: a sum over the window bits. -/
theorem opAt_mulVec_apply (y : M K m m) (x : V K N) (F : Fin N → Fin 2) :
    (opAt p h y *ᵥ x) F = ∑ g, y (win p h F) g * x (setWin p h F g) := by
  simp only [mulVec, dotProduct, opAt, ite_mul, zero_mul]
  rw [sum_agree p h F]
  simp only [win_setWin]

/-- An operator on a sub-window acts on the window factor. -/
theorem opAt_inner_mulVec_restr {i k : ℕ} (hi : i + k ≤ m) (h1 : p + i + k ≤ N) (y : M K k k) (x : V K N)
    (f : Fin N → Fin 2) (g : Fin m → Fin 2) :
    (opAt (p + i) h1 y *ᵥ x) (setWin p h f g) = (opAt i hi y *ᵥ restr p h f x) g := by
  rw [opAt_mulVec_apply, opAt_mulVec_apply, win_setWin_inner p h hi h1]
  simp only [restr, setWin_setWin_inner p h hi h1]

theorem restr_place {φ : (Fin N → Fin 2) → K} (hφ : OffWin p m φ) (w : V K m) (f : Fin N → Fin 2) :
    restr p h f (place p h φ w) = φ f • w := by
  funext g
  simp only [restr, place, win_setWin, Pi.smul_apply, smul_eq_mul]
  rw [← hφ f _ (agree_setWin p h f g)]

/-- q-symmetry on a window is q-symmetry of the window factor in every context. -/
theorem symOn_iff_restr (x : V K N) : SymOn A p h x ↔ ∀ f, IsSym A (restr p h f x) := by
  constructor
  · intro H f i hi
    funext g
    rw [← opAt_inner_mulVec_restr p h hi (by omega)]
    exact congrFun (H i hi) _
  · intro H i hi
    funext F
    rw [← setWin_win p h (Agree.refl p F), opAt_inner_mulVec_restr p h hi (by omega)]
    exact congrFun (H F i hi) _

/-- The coefficient of `u_j` on a q-symmetric window: `f ↦ x (f with 0^{m-j} 1^j on the window)`. -/
def symCoeff (x : V K N) (j : ℕ) : (Fin N → Fin 2) → K := fun f => x (setWin p h f (lead m j))

omit [Field K] in
theorem offWin_symCoeff (x : V K N) (j : ℕ) : OffWin p m (symCoeff p h x j) := fun f f' hff => by
  simp only [symCoeff, setWin_eq_of_agree p h hff]

/-- **A q-symmetric window factors through the `u_j`:** `x = Σ_{j ≤ m} φ_j ⊗ u_j` on the window, with
`φ_j = symCoeff x j` depending only on the other strands (`offWin_symCoeff`). -/
theorem eq_sum_of_symOn (hA : A ≠ 0) {x : V K N} (hx : SymOn A p h x) :
    x = ∑ j ∈ Finset.range (m + 1), place p h (symCoeff p h x j) (u A m j) := by
  funext F
  have := congrFun (eq_sum_of_isSym A hA _ ((symOn_iff_restr A p h x).1 hx F)) (win p h F)
  simp only [restr, setWin_win p h (Agree.refl p F)] at this
  rw [this, Finset.sum_apply, Finset.sum_apply]
  rfl

theorem symOn_place {φ : (Fin N → Fin 2) → K} (hφ : OffWin p m φ) {w : V K m} (hw : IsSym A w) :
    SymOn A p h (place p h φ w) := by
  rw [symOn_iff_restr]
  intro f
  rw [restr_place p h hφ]
  exact hw.smul A _

theorem SymOn.add {x y : V K N} (hx : SymOn A p h x) (hy : SymOn A p h y) : SymOn A p h (x + y) := by
  intro i hi; rw [mulVec_add, hx i hi, hy i hi, add_zero]

theorem SymOn.smul (c : K) {x : V K N} (hx : SymOn A p h x) : SymOn A p h (c • x) := by
  intro i hi; rw [mulVec_smul, hx i hi, smul_zero]

theorem SymOn.sum {ι : Type*} (s : Finset ι) {x : ι → V K N} (hx : ∀ i ∈ s, SymOn A p h (x i)) :
    SymOn A p h (∑ i ∈ s, x i) := by
  intro i hi
  rw [mulVec_sum]
  exact Finset.sum_eq_zero fun t ht => hx t ht i hi

/-- **Characterisation on a window:** `x` is q-symmetric on the window iff it is `Σ_{j ≤ m} φ_j ⊗ u_j` there with
coefficients `φ_j` depending only on the other strands. -/
theorem symOn_iff (hA : A ≠ 0) (x : V K N) :
    SymOn A p h x ↔ ∃ φ : ℕ → (Fin N → Fin 2) → K, (∀ j, OffWin p m (φ j)) ∧
      x = ∑ j ∈ Finset.range (m + 1), place p h (φ j) (u A m j) :=
  ⟨fun hx => ⟨symCoeff p h x, offWin_symCoeff p h x, eq_sum_of_symOn A p h hA hx⟩, fun ⟨_, hφ, hx⟩ =>
    hx ▸ SymOn.sum A p h _ fun j _ => symOn_place A p h (hφ j) (isSym_u A hA m j)⟩

/-- The coefficients `φ_j` keep the q-symmetry of `x` on any disjoint window, so the factorisation can be iterated
over several blocks. -/
theorem SymOn.symCoeff_disjoint {r k : ℕ} (hr : r + k ≤ N) (hd : p + m ≤ r ∨ r + k ≤ p) {x : V K N}
    (hx : SymOn A r hr x) (j : ℕ) : SymOn A r hr (symCoeff p h x j) := by
  intro i hi
  funext F
  have h1 : r + i + 2 ≤ N := by omega
  have hd' : p + m ≤ r + i ∨ r + i + 2 ≤ p := by omega
  have := congrFun (hx i hi) (setWin p h F (lead m j))
  rw [opAt_mulVec_apply, win_setWin_disjoint p h h1 hd'] at this
  rw [opAt_mulVec_apply]
  simp only [Coeff.symCoeff, ← setWin_comm p h h1 hd' F (lead m j)]
  exact this

omit [Field K] in
theorem Agree.setWin {r k : ℕ} (hr : r + k ≤ N) {f f' : Fin N → Fin 2}
    (hff : Agree p m f f') (g : Fin k → Fin 2) : Agree p m (setWin r hr f g) (setWin r hr f' g) := by
  intro t ht
  simp only [Coeff.setWin]
  split_ifs
  · rfl
  · exact hff t ht

omit [Field K] in
/-- A coefficient taken on another window keeps the independence of the window `p, …, p + m - 1`. -/
theorem offWin_symCoeff_of {r k : ℕ} (hr : r + k ≤ N) {φ : V K N} (hφ : OffWin p m φ) (j : ℕ) :
    OffWin p m (symCoeff r hr φ j) := fun _ _ hff =>
  hφ _ _ (hff.setWin p hr _)

end Block

/-! ### Jones–Wenzl boxes and cabled crossings in the tensor model -/

section Model
open JonesRec.TLC

variable (hA : A ≠ 0) {N : ℕ}

theorem tensorCat_mul_val (x y : (tensorCat A hA).End N) : (x * y).1 = x.1 * y.1 := rfl

/-- The tensor model has the loop value of the crossing variable `A` (`HδB`). -/
theorem tensorCat_HδB : TLCat.HδB (tensorCat A hA) A := tensorCat_δ A hA

/-- … and of `A⁻¹`, the negative crossing. -/
theorem tensorCat_HδB_inv : TLCat.HδB (tensorCat A hA) A⁻¹ := (tensorCat_HδB A hA).inv

/-- q-symmetry on a window is being killed by the letters `e_{p+1}, …, e_{p+m-1}` of `tensorCat`. -/
theorem symOn_iff_tensorCat (p : ℕ) {m : ℕ} (h : p + m ≤ N) (x : V K N) :
    SymOn A p h x ↔ ∀ i, 1 ≤ i → i < m → ((tensorCat A hA).e N (p + i)).1 *ᵥ x = 0 := by
  constructor
  · intro H i h1 h2
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [show p + (i' + 1) = p + i' + 1 by ring, tensorCat_e_val A hA N (p + i') (by omega)]
    exact H i' (by omega)
  · intro H i hi
    have := H (i + 1) (by omega) (by omega)
    rwa [show p + (i + 1) = p + i + 1 by ring, tensorCat_e_val A hA N (p + i) (by omega)] at this

/-- The two-sided ideal of the window's letters kills a vector the letters kill. -/
theorem mulVec_eq_zero_of_mem_I (p m : ℕ) {x : V K N}
    (hx : ∀ i, 1 ≤ i → i < m → ((tensorCat A hA).e N (p + i)).1 *ᵥ x = 0) {y : (tensorCat A hA).End N}
    (hy : y ∈ JW.I ((tensorCat A hA).tlShift N p) m) : y.1 *ᵥ x = 0 := by
  have hw : ∀ l : List ℕ, l ≠ [] → JW.InRange m l →
      (JW.word ((tensorCat A hA).tlShift N p) l).1 *ᵥ x = 0 := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons i l ih =>
      intro _ hr
      rw [JW.word_cons, tensorCat_mul_val, ← mulVec_mulVec]
      rcases l with _ | ⟨i', l⟩
      · show (((tensorCat A hA).e N (p + i)).1 *ᵥ ((1 : M K N N) *ᵥ x)) = 0
        rw [one_mulVec]
        exact hx i (hr i List.mem_cons_self).1 (hr i List.mem_cons_self).2
      · rw [ih (List.cons_ne_nil _ _) fun t ht => hr t (List.mem_cons_of_mem i ht), mulVec_zero]
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, hr, rfl⟩ := hy
    exact hw l hl hr
  | zero => exact zero_mulVec x
  | add y z _ _ hy hz =>
    show (y.1 + z.1) *ᵥ x = 0
    rw [add_mulVec, hy, hz, add_zero]
  | smul c y _ hy =>
    show (c • y.1) *ᵥ x = 0
    rw [smul_mulVec, hy, smul_zero]

/-- **The Jones–Wenzl box is the identity on a q-symmetric window** (`f = 1 + ` words in the window's letters). -/
theorem fsh_mulVec_of_symOn (p : ℕ) {m : ℕ} (h : p + m ≤ N) {x : V K N} (hx : SymOn A p h x) :
    ((tensorCat A hA).fsh N p m).1 *ᵥ x = x := by
  have := mulVec_eq_zero_of_mem_I A hA p m ((symOn_iff_tensorCat A hA p h x).1 hx)
    (JW.f_sub_one_mem ((tensorCat A hA).tlShift N p) m)
  rw [show (((tensorCat A hA).fsh N p m - 1 : (tensorCat A hA).End N)).1 =
    ((tensorCat A hA).fsh N p m).1 - 1 from rfl, sub_mulVec, one_mulVec, sub_eq_zero] at this
  exact this

/-- **The image of the Jones–Wenzl box is q-symmetric on its window** (`e_i f = 0`). -/
theorem symOn_fsh_mulVec (p : ℕ) {m : ℕ} (h : p + m ≤ N) (hΔ : JW.Good ((tensorCat A hA).tlShift N p) m)
    (x : V K N) : SymOn A p h (((tensorCat A hA).fsh N p m).1 *ᵥ x) := by
  rw [symOn_iff_tensorCat A hA p h]
  intro i h1 h2
  have := JW.e_mul_f ((tensorCat A hA).tlShift N p) m (by simp only [TLCat.tlShift_N]; omega) hΔ h1 h2
  rw [mulVec_mulVec, ← tensorCat_mul_val]
  rw [show (tensorCat A hA).e N (p + i) * (tensorCat A hA).fsh N p m = 0 from this]
  exact zero_mulVec x

/-- The Jones–Wenzl box fixes exactly the vectors that are q-symmetric on its window. -/
theorem fsh_mulVec_eq_self_iff (p : ℕ) {m : ℕ} (h : p + m ≤ N) (hΔ : JW.Good ((tensorCat A hA).tlShift N p) m)
    (x : V K N) : ((tensorCat A hA).fsh N p m).1 *ᵥ x = x ↔ SymOn A p h x :=
  ⟨fun hx => hx ▸ symOn_fsh_mulVec A hA p h hΔ x, fsh_mulVec_of_symOn A hA p h⟩

variable {B : K} (hB : B ≠ 0) (hδ : TLCat.HδB (tensorCat A hA) B)
include hB hδ

/-- **A cabled crossing carries the q-symmetry of the over-block along:** if `x` is q-symmetric on the `a`-block
`k, …, k + a - 1`, then `Xab x` is q-symmetric on the moved block `k + b, …, k + b + a - 1`. -/
theorem symOn_Xab_left {k a b : ℕ} (hn : k + a + b ≤ N) (h1 : k + a ≤ N) (h2 : k + b + a ≤ N) {x : V K N}
    (hx : SymOn A k h1 x) : SymOn A (k + b) h2 (((tensorCat A hA).Xab B N k a b).1 *ᵥ x) := by
  rw [symOn_iff_tensorCat A hA] at hx ⊢
  intro j hj1 hj2
  rw [mulVec_mulVec, ← tensorCat_mul_val, ← (tensorCat A hA).Xab_e_left hB hδ N k a b j hj1 hj2 hn,
    tensorCat_mul_val, ← mulVec_mulVec, hx j hj1 hj2, mulVec_zero]

/-- … and of the under-block: q-symmetry on `k + a, …, k + a + b - 1` becomes q-symmetry on `k, …, k + b - 1`. -/
theorem symOn_Xab_right {k a b : ℕ} (hn : k + a + b ≤ N) (h2 : k + b ≤ N) {x : V K N}
    (hx : SymOn A (k + a) hn x) : SymOn A k h2 (((tensorCat A hA).Xab B N k a b).1 *ᵥ x) := by
  rw [symOn_iff_tensorCat A hA] at hx ⊢
  intro j hj1 hj2
  rw [mulVec_mulVec, ← tensorCat_mul_val, ← (tensorCat A hA).Xab_e_right hB hδ N k a b j hj1 hj2 hn,
    tensorCat_mul_val, ← mulVec_mulVec, hx j hj1 hj2, mulVec_zero]

end Model

end JonesRec.Recon.Coeff

#print axioms JonesRec.Recon.Coeff.capP_mulVec_u
#print axioms JonesRec.Recon.Coeff.isSym_u
#print axioms JonesRec.Recon.Coeff.u_apply
#print axioms JonesRec.Recon.Coeff.card_weight_eq
#print axioms JonesRec.Recon.Coeff.norm_u_apply
#print axioms JonesRec.Recon.Coeff.isSym_iff
#print axioms JonesRec.Recon.Coeff.coeff_eq_of_eq_sum
#print axioms JonesRec.Recon.Coeff.symOn_iff
#print axioms JonesRec.Recon.Coeff.eq_sum_of_symOn
#print axioms JonesRec.Recon.Coeff.SymOn.symCoeff_disjoint
#print axioms JonesRec.Recon.Coeff.offWin_symCoeff_of
#print axioms JonesRec.Recon.Coeff.symOn_iff_tensorCat
#print axioms JonesRec.Recon.Coeff.fsh_mulVec_of_symOn
#print axioms JonesRec.Recon.Coeff.symOn_fsh_mulVec
#print axioms JonesRec.Recon.Coeff.fsh_mulVec_eq_self_iff
#print axioms JonesRec.Recon.Coeff.symOn_Xab_left
#print axioms JonesRec.Recon.Coeff.symOn_Xab_right
