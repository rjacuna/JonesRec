import JonesRec.TL.Tensor
import JonesRec.TL.Braid

set_option linter.unusedSimpArgs false

/-!
# Passing one strand across a q-symmetric block in the tensor model

A step of the linear coefficient bound.  In the tensor model `tensorCat A hA` (strands are factors of `K²`, maps are
matrices indexed by bit-strings, `TL/Tensor/Basic.lean`), the q-symmetric vector of weight `j` on `n` strands is
`u n j`, defined by the recursion `u_{n+1, j} = A^{2j} u_{n, j} ⊗ e₀ + u_{n, j-1} ⊗ e₁` (its closed form
`Σ_{|w| = j} A^{2 inv w} e_w`, with `inv w` the number of pairs `1` before `0`, is `u_apply` in `Coeff/Sym.lean`).  A single strand
crossing such a block by one Kauffman crossing per strand, `X = B · 1 + B⁻¹ · e` with `B = A` (positive) or
`B = A⁻¹` (negative), sends `e_s ⊗ u_j` or `u_j ⊗ e_s` to one monomial multiple of the moved configuration plus at
most one correction term of the next or previous weight.  Let `S` be the first strand moving right over `n` strands
(`X_n ⋯ X_1`, `X_1` first) and `L` the last strand moving left (`X_1 ⋯ X_n`, `X_n` first); negative exponents stand
for quotients of powers, as in the Lean statements.

* `sOver_pos_zero`, `sOver_pos_one` (`B = A`): `S (e₀ ⊗ u_j) = A^{n-2j} u_j ⊗ e₀` and
  `S (e₁ ⊗ u_j) = A^{2j-n} u_j ⊗ e₁ + A^{2j-n} (A^{2(j+1)} - A^{-2(j+1)}) u_{j+1} ⊗ e₀`;
* `sOver_neg_zero`, `sOver_neg_one` (`B = A⁻¹`):
  `S (e₀ ⊗ u_j) = A^{2j-n} u_j ⊗ e₀ - A^{-n} (A^{4(n+1-j)} - 1) u_{j-1} ⊗ e₁` (no second term for `j = 0`) and
  `S (e₁ ⊗ u_j) = A^{n-2j} u_j ⊗ e₁`;
* `sLeft_pos` (`B = A`): `L (u_j ⊗ e₀) = A^{n-2j} e₀ ⊗ u_j + A^{-(n+2)} (A^{4(n+1-j)} - 1) e₁ ⊗ u_{j-1}` (no
  second term for `j = 0`) and `L (u_j ⊗ e₁) = A^{2j-n} e₁ ⊗ u_j`;
* `sLeft_neg` (`B = A⁻¹`): `L (u_j ⊗ e₀) = A^{2j-n} e₀ ⊗ u_j` and
  `L (u_j ⊗ e₁) = A^{n-2j} e₁ ⊗ u_j - A^{-n} (A^{4(j+1)} - 1) e₀ ⊗ u_{j+1}`.

The formulas hold for every `j` (for `j > n` both sides are zero); the exponent `4(n+1-j)` of `sOver_neg_zero` and
`sLeft_pos` is written `A^{4(n+1)} / A^{4j}`, so no natural subtraction appears.  Each is proved by induction on
`n`, peeling the last strand of the block (`S (n+1) = Xlast n · (S n ⊗ 1)`, `L (n+1) = (L n ⊗ 1) · Xlast n`) and
comparing the two sides at every bit-string, which reduces to `2 × 2` arithmetic in the field.  (Not stated here: at
`|A| = 1` the monomial coefficients have modulus `1` and the correction coefficients modulus at most `2`.)

**Windows.**  `opAt p h x` is the operator `x` on the window of strands `p, …, p + m - 1` of `N` and the identity
elsewhere (`1_p ⊗ x ⊗ 1`).  It is defined through the bits on the window (`win`) and agreement off it (`Agree`), so
no cast between `Fin (p + m + r)` and `Fin N` is needed.  It is multiplicative, unital and linear (`opAt_mul`,
`opAt_one`, `opAt_add`, `opAt_smul`); it is unchanged by widening the window with a through strand (`opAt_wrM`) or
by adding a strand to the whole diagram (`wrM_opAt`); and `e` on the last two strands of a window is `e` on those two
strands (`opAt_eLast`).  From these, in `tensorCat A hA`:

* `tensorCat_e_val`, `tensorCat_X_val`: the letter `e_{i+1}` and the crossing `X B N (i+1)` are `e` and `Xlast` on
  the window `i, i + 1`;
* `tensorCat_sOver_val`: `(sOver B N p b).1 = opAt p h (S A B b)`, on the window `p, …, p + b`;
* `tensorCat_sLeft_val`: `(sLeft B N p a).1 = opAt p h (L A B a)`, on the window `p, …, p + a`.

A vector `place p h φ w = (f ↦ φ f · w (win f))` has the factor `w` on the window.  When `φ` depends only on the
other strands (`OffWin`), an operator on the window acts on `w` alone (`opAt_mulVec_place`), so the eight passes hold
for `tensorCat`'s `sOver` and `sLeft` at every position `p` of every `N` (`sOver_pos_zero_at`, …,
`sLeft_neg_one_at`).

Mathlib supplies the matrices, the `Fin.snoc`/`Fin.cons` calculus and `Finset.sum_nbij'` (used in `sum_agree` to
reindex a sum over the points that agree off a window as a sum over the window bits).  `TL/Tensor/Basic.lean`
supplies `cupEnd`, `capEnd`, `wrM` and `sum_snoc`, and `TL/Braid.lean` the diagrammatic `sOver` and `sLeft`.

**Headlines.** `sOver_pos_zero`, `sOver_pos_one`, `sOver_neg_zero`, `sOver_neg_one`, `sLeft_pos`, `sLeft_neg`;
`tensorCat_X_val`, `tensorCat_sOver_val`, `tensorCat_sLeft_val`; `opAt_mulVec_place`,
`tensorCat_sOver_mulVec_place`, `tensorCat_sLeft_mulVec_place`; the eight `…_at` corollaries.
-/

namespace JonesRec.Recon.Coeff
open JonesRec.TLC.Tensor Matrix

variable {K : Type*} [Field K] (A B : K)

/-- Vectors on `m` strands: functions of the bit-string basis of `(K²)^{⊗m}`. -/
abbrev V (K : Type*) (m : ℕ) := (Fin m → Fin 2) → K

/-- `v ⊗ e_a` (a strand appended on the right). -/
def tens {m : ℕ} (v : V K m) (a : Fin 2) : V K (m + 1) :=
  fun f => if f (Fin.last m) = a then v (Fin.init f) else 0

/-- `e_s ⊗ v` (a strand prepended on the left). -/
def pre {m : ℕ} (s : Fin 2) (v : V K m) : V K (m + 1) :=
  fun f => if f 0 = s then v (Fin.tail f) else 0

/-- The q-symmetric vector `u_j` on `n` strands, defined by the `snoc` recursion
`u_{n+1, j} = A^{2j} u_{n, j} ⊗ e₀ + u_{n, j-1} ⊗ e₁`.  Its closed form
`Σ_{|w| = j} A^{2 inv w} e_w`, with `inv w` the number of pairs `1` before `0`, is `u_apply` (`Coeff/Sym.lean`);
this file uses only the recursion. -/
def u : (n : ℕ) → ℕ → V K n
  | 0, j => fun _ => if j = 0 then 1 else 0
  | n + 1, j => A ^ (2 * j) • tens (u n j) 0 + (if j = 0 then 0 else tens (u n (j - 1)) 1)

/-- `e` on the last two of `n + 2` strands. -/
def eLast (n : ℕ) : M K (n + 2) (n + 2) := cupEnd A n * capEnd A n

/-- The Kauffman crossing `B · 1 + B⁻¹ · e` on the last two strands (`B = A` positive, `B = A⁻¹` negative). -/
def Xlast (n : ℕ) : M K (n + 2) (n + 2) := B • (1 : M K (n + 2) (n + 2)) + B⁻¹ • eLast A n

/-- The first strand crosses the `n` strands to its right, `X_n ⋯ X_1` (`X_1` first); `TLCat.sOver`. -/
def S : (n : ℕ) → M K (n + 1) (n + 1)
  | 0 => 1
  | n + 1 => Xlast A B n * wrM (S n)

/-- The last strand crosses the `n` strands to its left, `X_1 ⋯ X_n` (`X_n` first); `TLCat.sLeft`. -/
def L : (n : ℕ) → M K (n + 1) (n + 1)
  | 0 => 1
  | n + 1 => wrM (L n) * Xlast A B n

/-! ### Vector calculus -/

@[simp] theorem tens_snoc {m : ℕ} (v : V K m) (a b : Fin 2) (f : Fin m → Fin 2) :
    tens v a (Fin.snoc f b) = if b = a then v f else 0 := by
  simp [tens, Fin.snoc_last, Fin.init_snoc]

@[simp] theorem pre_cons {m : ℕ} (s x : Fin 2) (v : V K m) (h : Fin m → Fin 2) :
    pre s v (Fin.cons x h) = if x = s then v h else 0 := by
  simp [pre, Fin.tail_cons, Fin.cons_zero]

theorem pre_tens {m : ℕ} (s a : Fin 2) (v : V K m) : pre s (tens v a) = tens (pre s v) a := by
  funext f
  rw [← Fin.cons_self_tail f, ← Fin.snoc_init_self (Fin.tail f), Fin.cons_snoc_eq_snoc_cons]
  simp only [tens_snoc, pre_cons]
  rw [← Fin.cons_snoc_eq_snoc_cons, pre_cons, tens_snoc]
  split_ifs <;> rfl

theorem pre_add {m : ℕ} (s : Fin 2) (v w : V K m) : pre s (v + w) = pre s v + pre s w := by
  funext f; simp only [pre, Pi.add_apply]; split_ifs <;> simp

theorem pre_smul {m : ℕ} (s : Fin 2) (c : K) (v : V K m) : pre s (c • v) = c • pre s v := by
  funext f; simp only [pre, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem pre_zero {m : ℕ} (s : Fin 2) : pre s (0 : V K m) = 0 := by
  funext f; simp [pre]

theorem tens_add {m : ℕ} (a : Fin 2) (v w : V K m) : tens (v + w) a = tens v a + tens w a := by
  funext f; simp only [tens, Pi.add_apply]; split_ifs <;> simp

theorem tens_smul {m : ℕ} (a : Fin 2) (c : K) (v : V K m) : tens (c • v) a = c • tens v a := by
  funext f; simp only [tens, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem tens_sub {m : ℕ} (a : Fin 2) (v w : V K m) : tens (v - w) a = tens v a - tens w a := by
  funext f; simp only [tens, Pi.sub_apply]; split_ifs <;> simp

theorem tens_zero {m : ℕ} (a : Fin 2) : tens (0 : V K m) a = 0 := by
  funext f; simp [tens]

theorem wrM_mulVec_tens {n m : ℕ} (x : M K n m) (v : V K n) (a : Fin 2) :
    wrM x *ᵥ tens v a = tens (x *ᵥ v) a := by
  funext f
  rw [← Fin.snoc_init_self f]
  simp only [mulVec, dotProduct, tens_snoc]
  simp only [sum_snoc, wrM_snoc, tens_snoc]
  by_cases h : f (Fin.last m) = a <;> simp [h]

theorem capEnd_mulVec {n : ℕ} (y : V K (n + 2)) (g : Fin n → Fin 2) :
    (capEnd A n *ᵥ y) g = ∑ a : Fin 2, ∑ b : Fin 2, C A a b * y (Fin.snoc (Fin.snoc g a) b) := by
  simp only [mulVec, dotProduct]
  simp only [sum_snoc (α := Fin 2), capEnd_snoc]
  simp [ite_mul, Finset.sum_ite_eq]

theorem cupEnd_mulVec_snoc {n : ℕ} (x : V K n) (g : Fin n → Fin 2) (c d : Fin 2) :
    (cupEnd A n *ᵥ x) (Fin.snoc (Fin.snoc g c) d) = U A c d * x g := by
  simp only [mulVec, dotProduct, cupEnd_snoc]
  simp [ite_mul, Finset.sum_ite_eq]

theorem eLast_mulVec_snoc {n : ℕ} (y : V K (n + 2)) (g : Fin n → Fin 2) (c d : Fin 2) :
    (eLast A n *ᵥ y) (Fin.snoc (Fin.snoc g c) d) =
      U A c d * ∑ a : Fin 2, ∑ b : Fin 2, C A a b * y (Fin.snoc (Fin.snoc g a) b) := by
  rw [eLast, ← mulVec_mulVec, cupEnd_mulVec_snoc, capEnd_mulVec]

@[simp] theorem u_succ_snoc (n j : ℕ) (g : Fin n → Fin 2) (c : Fin 2) :
    u A (n + 1) j (Fin.snoc g c) =
      A ^ (2 * j) * (if c = 0 then u A n j g else 0) + (if j = 0 then 0 else if c = 1 then u A n (j - 1) g else 0) := by
  simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = 0 <;> fin_cases c <;> simp [hj]

theorem Xlast_mulVec_snoc {n : ℕ} (y : V K (n + 2)) (g : Fin n → Fin 2) (c d : Fin 2) :
    (Xlast A B n *ᵥ y) (Fin.snoc (Fin.snoc g c) d) =
      B * y (Fin.snoc (Fin.snoc g c) d) +
        B⁻¹ * (U A c d * ∑ a : Fin 2, ∑ b : Fin 2, C A a b * y (Fin.snoc (Fin.snoc g a) b)) := by
  rw [Xlast, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eLast_mulVec_snoc]

theorem base_pre_eq_tens (s : Fin 2) (v : V K 0) : pre s v = tens v s := by
  funext f
  simp only [pre, tens]
  have h1 : Fin.tail f = Fin.init f := Subsingleton.elim _ _
  rw [h1]; rfl

/-! ### The crossing on two tensored strands -/

/-- Splitting a point of `n + 2` strands as `g`, then two bits. -/
theorem exists_snoc_snoc {n : ℕ} (f : Fin (n + 2) → Fin 2) : ∃ g c d, f = Fin.snoc (Fin.snoc g c) d :=
  ⟨_, _, _, by rw [Fin.snoc_init_self, Fin.snoc_init_self]⟩

theorem Xlast_tens_tens {n : ℕ} (v : V K n) (c s : Fin 2) :
    Xlast A B n *ᵥ tens (tens v c) s = ∑ x : Fin 2, ∑ y : Fin 2,
      (B * (if x = c ∧ y = s then 1 else 0) + B⁻¹ * (U A x y * C A c s)) • tens (tens v x) y := by
  funext f
  obtain ⟨g, x, y, rfl⟩ := exists_snoc_snoc f
  rw [Xlast_mulVec_snoc]
  simp only [Finset.sum_apply, tens_snoc, Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;> fin_cases c <;> fin_cases s <;> simp <;> ring

theorem tens_cons_snoc {m : ℕ} (v : V K (m + 1)) (a y y' : Fin 2) (g : Fin m → Fin 2) :
    tens v y' (Fin.cons a (Fin.snoc g y)) = if y = y' then v (Fin.cons a g) else 0 := by
  rw [Fin.cons_snoc_eq_snoc_cons, tens_snoc]

/-- Splitting a point of `n + 2` strands as a bit, then `g`, then a bit. -/
theorem exists_cons_snoc {n : ℕ} (f : Fin (n + 2) → Fin 2) : ∃ a g y, f = Fin.cons a (Fin.snoc g y) :=
  ⟨_, _, _, by rw [Fin.snoc_init_self, Fin.cons_self_tail]⟩

/-! ### Passing one strand over a q-symmetric block -/

theorem S_succ_mulVec (n : ℕ) (v : V K (n + 1)) (a : Fin 2) :
    S A B (n + 1) *ᵥ tens v a = Xlast A B n *ᵥ tens (S A B n *ᵥ v) a := by
  rw [S, ← mulVec_mulVec, wrM_mulVec_tens]

theorem pre_u_succ (s : Fin 2) (n j : ℕ) :
    pre s (u A (n + 1) j) = A ^ (2 * j) • tens (pre s (u A n j)) 0 +
      (if j = 0 then 0 else tens (pre s (u A n (j - 1))) 1) := by
  rw [u, pre_add, pre_smul, pre_tens]
  split_ifs
  · rw [pre_zero]
  · rw [pre_tens]

theorem u_succ (n j : ℕ) :
    u A (n + 1) j = A ^ (2 * j) • tens (u A n j) 0 + (if j = 0 then 0 else tens (u A n (j - 1)) 1) := rfl

/-- **sOver, positive, spin 0:** `S (e₀ ⊗ u_j) = A^{n-2j} (u_j ⊗ e₀)`. -/
theorem sOver_pos_zero (hA : A ≠ 0) : ∀ (n j : ℕ),
    S A A n *ᵥ pre 0 (u A n j) = (A ^ n / A ^ (2 * j)) • tens (u A n j) 0
  | 0, j => by
    rw [S, one_mulVec, base_pre_eq_tens]
    funext f; simp only [Pi.smul_apply, smul_eq_mul, tens, u]
    split_ifs with h1 h2 <;> simp_all
  | n + 1, j => by
    rw [pre_u_succ, mulVec_add, mulVec_smul, S_succ_mulVec, sOver_pos_zero hA n j]
    rcases j with _ | j
    · funext f
      obtain ⟨g, c, d, rfl⟩ := exists_snoc_snoc f
      fin_cases c <;> fin_cases d
      all_goals simp [Xlast_mulVec_snoc, U, C, u_succ_snoc, hA]
      all_goals field_simp
      all_goals ring
    · rw [if_neg (by omega), S_succ_mulVec, Nat.add_sub_cancel, sOver_pos_zero hA n j]
      funext f
      obtain ⟨g, c, d, rfl⟩ := exists_snoc_snoc f
      fin_cases c <;> fin_cases d
      all_goals simp [Xlast_mulVec_snoc, U, C, u_succ_snoc, hA]
      all_goals field_simp
      all_goals ring

/-- **sOver, positive, spin 1:**
`S (e₁ ⊗ u_j) = A^{2j-n} (u_j ⊗ e₁) + A^{2j-n} (A^{2(j+1)} - A^{-2(j+1)}) (u_{j+1} ⊗ e₀)`. -/
theorem sOver_pos_one (hA : A ≠ 0) : ∀ (n j : ℕ),
    S A A n *ᵥ pre 1 (u A n j) = (A ^ (2 * j) / A ^ n) • tens (u A n j) 1 +
      (A ^ (2 * j) * (A ^ (2 * (j + 1)) - (A ^ (2 * (j + 1)))⁻¹) / A ^ n) • tens (u A n (j + 1)) 0
  | 0, j => by
    rw [S, one_mulVec, base_pre_eq_tens]
    funext f; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tens, u]
    split_ifs <;> simp_all
  | n + 1, j => by
    rw [pre_u_succ, mulVec_add, mulVec_smul, S_succ_mulVec, sOver_pos_one hA n j]
    rcases j with _ | j
    · funext f
      obtain ⟨g, c, d, rfl⟩ := exists_snoc_snoc f
      fin_cases c <;> fin_cases d
      all_goals simp [Xlast_mulVec_snoc, U, C, u_succ_snoc, hA]
      all_goals field_simp
      all_goals ring
    · rw [if_neg (by omega), S_succ_mulVec, Nat.add_sub_cancel, sOver_pos_one hA n j]
      funext f
      obtain ⟨g, c, d, rfl⟩ := exists_snoc_snoc f
      fin_cases c <;> fin_cases d
      all_goals simp [Xlast_mulVec_snoc, U, C, u_succ_snoc, hA]
      all_goals field_simp
      all_goals ring

/-- **sOver, negative, spin 1:** `S⁻ (e₁ ⊗ u_j) = A^{n-2j} (u_j ⊗ e₁)`. -/
theorem sOver_neg_one (hA : A ≠ 0) : ∀ (n j : ℕ),
    S A A⁻¹ n *ᵥ pre 1 (u A n j) = (A ^ n / A ^ (2 * j)) • tens (u A n j) 1
  | 0, j => by
    rw [S, one_mulVec, base_pre_eq_tens]
    funext f; simp only [Pi.smul_apply, smul_eq_mul, tens, u]
    split_ifs with h1 h2 <;> simp_all
  | n + 1, j => by
    rw [pre_u_succ, mulVec_add, mulVec_smul, S_succ_mulVec, sOver_neg_one hA n j]
    rcases j with _ | j
    · funext f
      obtain ⟨g, c, d, rfl⟩ := exists_snoc_snoc f
      fin_cases c <;> fin_cases d
      all_goals simp [Xlast_mulVec_snoc, U, C, u_succ_snoc, hA]
      all_goals field_simp
      all_goals ring
    · rw [if_neg (by omega), S_succ_mulVec, Nat.add_sub_cancel, sOver_neg_one hA n j]
      funext f
      obtain ⟨g, c, d, rfl⟩ := exists_snoc_snoc f
      fin_cases c <;> fin_cases d
      all_goals simp [Xlast_mulVec_snoc, U, C, u_succ_snoc, hA]
      all_goals field_simp
      all_goals ring

/-- **sOver, negative, spin 0:**
`S⁻ (e₀ ⊗ u_j) = A^{2j-n} (u_j ⊗ e₀) - A^{-n} (A^{4(n+1-j)} - 1) (u_{j-1} ⊗ e₁)` (no second term for `j = 0`). -/
theorem sOver_neg_zero (hA : A ≠ 0) : ∀ (n j : ℕ),
    S A A⁻¹ n *ᵥ pre 0 (u A n j) = (A ^ (2 * j) / A ^ n) • tens (u A n j) 0 -
      (if j = 0 then 0 else ((A ^ (4 * (n + 1)) / A ^ (4 * j) - 1) / A ^ n) • tens (u A n (j - 1)) 1)
  | 0, j => by
    rw [S, one_mulVec, base_pre_eq_tens]
    funext f
    rcases j with _ | _ | j <;> simp [tens, u, hA]
  | n + 1, j => by
    rcases j with _ | _ | j
    · rw [pre_u_succ, if_pos rfl, add_zero, mulVec_smul, S_succ_mulVec, sOver_neg_zero hA n 0]
      funext f
      obtain ⟨g, c, d, rfl⟩ := exists_snoc_snoc f
      fin_cases c <;> fin_cases d
      all_goals simp [Xlast_mulVec_snoc, U, C, u_succ_snoc, hA]
      all_goals field_simp
      all_goals ring
    · rw [pre_u_succ, if_neg (by omega), mulVec_add, mulVec_smul, S_succ_mulVec, S_succ_mulVec,
        sOver_neg_zero hA n, sOver_neg_zero hA n]
      funext f
      obtain ⟨g, c, d, rfl⟩ := exists_snoc_snoc f
      fin_cases c <;> fin_cases d
      all_goals simp [Xlast_mulVec_snoc, U, C, u_succ_snoc, hA]
      all_goals field_simp
      all_goals ring
    · rw [pre_u_succ, if_neg (by omega), mulVec_add, mulVec_smul, S_succ_mulVec, S_succ_mulVec,
        sOver_neg_zero hA n, sOver_neg_zero hA n]
      funext f
      obtain ⟨g, c, d, rfl⟩ := exists_snoc_snoc f
      fin_cases c <;> fin_cases d
      all_goals simp [Xlast_mulVec_snoc, U, C, u_succ_snoc, hA]
      all_goals field_simp
      all_goals ring

/-! ### Passing one strand leftwards under a q-symmetric block -/

theorem L_succ_mulVec (n : ℕ) (v : V K (n + 2)) :
    L A B (n + 1) *ᵥ v = wrM (L A B n) *ᵥ (Xlast A B n *ᵥ v) := by
  rw [L, ← mulVec_mulVec]

/-- **sLeft, positive:** `L (u_j ⊗ e₀) = A^{n-2j} (e₀ ⊗ u_j) + A^{-(n+2)} (A^{4(n+1-j)} - 1) (e₁ ⊗ u_{j-1})` (no
second term for `j = 0`), and `L (u_j ⊗ e₁) = A^{2j-n} (e₁ ⊗ u_j)`. -/
theorem sLeft_pos (hA : A ≠ 0) : ∀ (n j : ℕ),
    L A A n *ᵥ tens (u A n j) 0 = (A ^ n / A ^ (2 * j)) • pre 0 (u A n j) +
      (if j = 0 then 0 else ((A ^ (4 * (n + 1)) / A ^ (4 * j) - 1) / A ^ (n + 2)) • pre 1 (u A n (j - 1))) ∧
    L A A n *ᵥ tens (u A n j) 1 = (A ^ (2 * j) / A ^ n) • pre 1 (u A n j)
  | 0, j => by
    simp only [L, one_mulVec, ← base_pre_eq_tens]
    constructor <;> funext f <;> rcases j with _ | _ | j <;> simp [pre, u, hA]
  | n + 1, j => by
    have h0 := fun j => (sLeft_pos hA n j).1
    have h1 := fun j => (sLeft_pos hA n j).2
    rcases j with _ | _ | j <;> constructor
    all_goals
      rw [L_succ_mulVec]
      simp only [u_succ, Nat.add_one_ne_zero, eq_self_iff_true, ↓reduceIte, Nat.add_sub_cancel, tens_add,
        tens_smul, tens_zero, add_zero, mulVec_add, mulVec_smul, mulVec_zero, Xlast_tens_tens, Fin.sum_univ_two,
        wrM_mulVec_tens, h0, h1]
      funext f
      obtain ⟨a, g, y, rfl⟩ := exists_cons_snoc f
      fin_cases a <;> fin_cases y
    all_goals simp [pre_cons, tens_cons_snoc, tens_snoc, U, C, hA]
    all_goals field_simp
    all_goals ring

/-- **sLeft, negative:** `L⁻ (u_j ⊗ e₀) = A^{2j-n} (e₀ ⊗ u_j)`, and
`L⁻ (u_j ⊗ e₁) = A^{n-2j} (e₁ ⊗ u_j) - A^{-n} (A^{4(j+1)} - 1) (e₀ ⊗ u_{j+1})`. -/
theorem sLeft_neg (hA : A ≠ 0) : ∀ (n j : ℕ),
    L A A⁻¹ n *ᵥ tens (u A n j) 0 = (A ^ (2 * j) / A ^ n) • pre 0 (u A n j) ∧
    L A A⁻¹ n *ᵥ tens (u A n j) 1 = (A ^ n / A ^ (2 * j)) • pre 1 (u A n j) -
      ((A ^ (4 * (j + 1)) - 1) / A ^ n) • pre 0 (u A n (j + 1))
  | 0, j => by
    simp only [L, one_mulVec, ← base_pre_eq_tens]
    constructor <;> funext f <;> rcases j with _ | _ | j <;> simp [pre, u, hA]
  | n + 1, j => by
    have h0 := fun j => (sLeft_neg hA n j).1
    have h1 := fun j => (sLeft_neg hA n j).2
    rcases j with _ | _ | j <;> constructor
    all_goals
      rw [L_succ_mulVec]
      simp only [u_succ, Nat.add_one_ne_zero, eq_self_iff_true, ↓reduceIte, Nat.add_sub_cancel, tens_add,
        tens_smul, tens_zero, tens_sub, add_zero, mulVec_add, mulVec_smul, mulVec_zero, Xlast_tens_tens,
        Fin.sum_univ_two, wrM_mulVec_tens, h0, h1]
      funext f
      obtain ⟨a, g, y, rfl⟩ := exists_cons_snoc f
      fin_cases a <;> fin_cases y
    all_goals simp [pre_cons, tens_cons_snoc, tens_snoc, U, C, hA]
    all_goals field_simp
    all_goals ring

/-! ### Operators on a window of strands -/

section Window
variable {N : ℕ}

/-- Strand `p + i` of `N`: the `i`-th strand of the window `p, …, p + m - 1` (zero-based). -/
def winIdx (p : ℕ) {m : ℕ} (h : p + m ≤ N) (i : Fin m) : Fin N := ⟨p + i, by omega⟩

/-- The bits of `f` on the window. -/
def win (p : ℕ) {m : ℕ} (h : p + m ≤ N) (f : Fin N → Fin 2) : Fin m → Fin 2 := fun i => f (winIdx p h i)

/-- `f` with its bits on the window replaced by `g`. -/
def setWin (p : ℕ) {m : ℕ} (_h : p + m ≤ N) (f : Fin N → Fin 2) (g : Fin m → Fin 2) : Fin N → Fin 2 :=
  fun t => if ht : p ≤ (t : ℕ) ∧ (t : ℕ) < p + m then g ⟨t - p, by omega⟩ else f t

/-- `f` and `g` agree off the window `p, …, p + m - 1`. -/
def Agree (p m : ℕ) (f g : Fin N → Fin 2) : Prop :=
  ∀ t : Fin N, ¬ (p ≤ (t : ℕ) ∧ (t : ℕ) < p + m) → f t = g t

instance (p m : ℕ) (f g : Fin N → Fin 2) : Decidable (Agree p m f g) := by unfold Agree; infer_instance

/-- The operator `x` on the window `p, …, p + m - 1` of `N` strands and the identity on the other strands,
`1_p ⊗ x ⊗ 1_{N - p - m}`. -/
def opAt (p : ℕ) {m : ℕ} (h : p + m ≤ N) (x : M K m m) : M K N N :=
  fun f g => if Agree p m f g then x (win p h f) (win p h g) else 0

variable (p : ℕ) {m : ℕ} (h : p + m ≤ N)

omit [Field K] in
theorem Agree.refl (f : Fin N → Fin 2) : Agree p m f f := fun _ _ => rfl

omit [Field K] in
theorem Agree.symm {p m : ℕ} {f g : Fin N → Fin 2} (hfg : Agree p m f g) : Agree p m g f :=
  fun t ht => (hfg t ht).symm

omit [Field K] in
@[simp] theorem win_setWin (f : Fin N → Fin 2) (g : Fin m → Fin 2) : win p h (setWin p h f g) = g := by
  funext i
  simp only [win, setWin, winIdx]
  rw [dif_pos (by omega)]
  congr 1; ext; simp

omit [Field K] in
theorem agree_setWin (f : Fin N → Fin 2) (g : Fin m → Fin 2) : Agree p m f (setWin p h f g) := by
  intro t ht
  simp only [setWin]; rw [dif_neg ht]

omit [Field K] in
theorem setWin_win {f g : Fin N → Fin 2} (hfg : Agree p m f g) : setWin p h f (win p h g) = g := by
  funext t
  simp only [setWin, win, winIdx]
  split_ifs with ht
  · congr 1; ext; simp only; omega
  · exact hfg t ht

omit [Field K] in
@[simp] theorem agree_setWin_left_iff (f k : Fin N → Fin 2) (g : Fin m → Fin 2) :
    Agree p m (setWin p h f g) k ↔ Agree p m f k := by
  constructor
  · intro H t ht; rw [← H t ht]; simp only [setWin]; rw [dif_neg ht]
  · intro H t ht; simp only [setWin]; rw [dif_neg ht]; exact H t ht

omit [Field K] in
theorem eq_of_agree_win {f g : Fin N → Fin 2} (hfg : Agree p m f g) (hw : win p h f = win p h g) : f = g := by
  rw [← setWin_win p h (Agree.refl p f), hw, setWin_win p h hfg]

/-- Summing over the points that agree with `f` off the window is summing over the window bits. -/
theorem sum_agree (f : Fin N → Fin 2) (F : (Fin N → Fin 2) → K) :
    ∑ g, (if Agree p m f g then F g else 0) = ∑ g' : Fin m → Fin 2, F (setWin p h f g') := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (win p h) (setWin p h f) (fun _ _ => Finset.mem_univ _) (fun g' _ => ?_)
    (fun g hg => ?_) (fun g' _ => win_setWin p h f g') (fun g hg => ?_)
  · simp [Finset.mem_filter, agree_setWin]
  · exact setWin_win p h (Finset.mem_filter.1 hg).2
  · rw [setWin_win p h (Finset.mem_filter.1 hg).2]

theorem opAt_mul (x y : M K m m) : opAt p h x * opAt p h y = opAt p h (x * y) := by
  ext f k
  simp only [Matrix.mul_apply, opAt, ite_mul, zero_mul]
  rw [sum_agree p h f]
  simp only [win_setWin, agree_setWin_left_iff]
  by_cases hfk : Agree p m f k <;> simp [hfk]

theorem opAt_one : opAt p h (1 : M K m m) = 1 := by
  ext f g
  simp only [opAt, Matrix.one_apply]
  by_cases hfg : f = g
  · subst hfg; simp [Agree.refl]
  · rw [if_neg hfg]
    split_ifs with h1 h2
    · exact absurd (eq_of_agree_win p h h1 h2) hfg
    · rfl
    · rfl

theorem opAt_add (x y : M K m m) : opAt p h (x + y) = opAt p h x + opAt p h y := by
  ext f g; simp only [opAt, Matrix.add_apply]; split_ifs <;> simp

theorem opAt_smul (c : K) (x : M K m m) : opAt p h (c • x) = c • opAt p h x := by
  ext f g; simp only [opAt, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

omit [Field K] in
theorem agree_succ_iff (f g : Fin N → Fin 2) (h' : p + (m + 1) ≤ N) :
    Agree p m f g ↔ Agree p (m + 1) f g ∧ f ⟨p + m, by omega⟩ = g ⟨p + m, by omega⟩ := by
  constructor
  · intro H
    exact ⟨fun t ht => H t (by omega), H _ (by simp)⟩
  · rintro ⟨H, H'⟩ t ht
    by_cases hpm : (t : ℕ) = p + m
    · have : t = ⟨p + m, by omega⟩ := Fin.ext hpm
      rw [this]; exact H'
    · exact H t (by omega)

/-- Widening the window to the right by a through strand. -/
theorem opAt_wrM (h' : p + (m + 1) ≤ N) (x : M K m m) : opAt p h' (wrM x) = opAt p h x := by
  ext f g
  simp only [opAt, wrM]
  have hi : ∀ k : Fin N → Fin 2, Fin.init (win p h' k) = win p h k := fun _ => rfl
  rw [hi, hi]
  by_cases H : Agree p m f g
  · have H2 := (agree_succ_iff p f g h').1 H
    rw [if_pos H2.1, if_pos H, if_pos]
    exact H2.2
  · rw [if_neg H]
    split_ifs with h1 h2
    · exact absurd ((agree_succ_iff p f g h').2 ⟨h1, h2⟩) H
    · rfl
    · rfl

omit [Field K] in
theorem agree_left_iff (f g : Fin N → Fin 2) (h' : p + (m + 1) ≤ N) :
    Agree (p + 1) m f g ↔ Agree p (m + 1) f g ∧ f ⟨p, by omega⟩ = g ⟨p, by omega⟩ := by
  constructor
  · intro H
    exact ⟨fun t ht => H t (by omega), H _ (by simp)⟩
  · rintro ⟨H, H'⟩ t ht
    by_cases hp : (t : ℕ) = p
    · have : t = ⟨p, by omega⟩ := Fin.ext hp
      rw [this]; exact H'
    · exact H t (by omega)

omit [Field K] in
theorem agree_snoc_iff (h : p + m ≤ N) (f g : Fin N → Fin 2) (a b : Fin 2) :
    Agree p m (Fin.snoc f a : Fin (N + 1) → Fin 2) (Fin.snoc g b) ↔ Agree p m f g ∧ a = b := by
  constructor
  · intro H
    refine ⟨fun t ht => ?_, ?_⟩
    · have := H (Fin.castSucc t) (by simpa using ht)
      simpa using this
    · have := H (Fin.last N) (by simp; omega)
      simpa using this
  · rintro ⟨H, rfl⟩ t ht
    induction t using Fin.lastCases with
    | last => simp
    | cast t => simpa using H t (by simpa using ht)

omit [Field K] in
theorem win_snoc (h' : p + m ≤ N + 1) (f : Fin N → Fin 2) (a : Fin 2) :
    win p h' (Fin.snoc f a : Fin (N + 1) → Fin 2) = win p h f := by
  funext i
  simp only [win, winIdx]
  have : (⟨p + i, by omega⟩ : Fin (N + 1)) = Fin.castSucc ⟨p + i, by omega⟩ := rfl
  rw [this, Fin.snoc_castSucc]

/-- Adding a through strand on the right of the whole diagram keeps the window. -/
theorem wrM_opAt (h' : p + m ≤ N + 1) (x : M K m m) : wrM (opAt p h x) = opAt p h' x := by
  apply ext_snoc
  intro f a g b
  rw [wrM_snoc]
  simp only [opAt, win_snoc p h h', agree_snoc_iff p h]
  by_cases hab : a = b <;> by_cases H : Agree p m f g <;> simp [hab, H]

omit [Field K] in
theorem win_zero (h0 : 0 + N ≤ N) (f : Fin N → Fin 2) : win 0 h0 f = f := by
  funext i; simp only [win, winIdx]; congr 1; ext; simp

/-- The window of all strands. -/
theorem opAt_zero_self (h0 : 0 + N ≤ N) (x : M K N N) : opAt 0 h0 x = x := by
  ext f g
  simp only [opAt, win_zero]
  rw [if_pos (show Agree 0 N f g from fun t ht => absurd ⟨Nat.zero_le _, by omega⟩ ht)]

end Window

/-! ### `e` and the crossing on a window -/

theorem eLast_apply (q : ℕ) (F G : Fin (q + 2) → Fin 2) :
    eLast A q F G = if Fin.init (Fin.init F) = Fin.init (Fin.init G) then
      U A (Fin.init F (Fin.last q)) (F (Fin.last (q + 1))) * C A (Fin.init G (Fin.last q)) (G (Fin.last (q + 1)))
      else 0 := by
  simp only [eLast, Matrix.mul_apply, cupEnd, capEnd]
  simp [ite_mul, Finset.sum_ite_eq]

/-- `e` on the last two strands of the window `p, …, p + q + 1` is `e` on the window `p + q, p + q + 1`. -/
theorem opAt_eLast {N p q r : ℕ} (h : p + (q + 2) ≤ N) (h' : r + 2 ≤ N) (hr : r = p + q) :
    opAt p h (eLast A q) = opAt r h' (eLast A 0) := by
  subst hr
  ext f g
  simp only [opAt, eLast_apply]
  have key : (Agree p (q + 2) f g ∧ Fin.init (Fin.init (win p h f)) = Fin.init (Fin.init (win p h g))) ↔
      Agree (p + q) 2 f g := by
    constructor
    · rintro ⟨H, H'⟩ t ht
      by_cases hin : p ≤ (t : ℕ) ∧ (t : ℕ) < p + (q + 2)
      · have e : (⟨p + (t - p), by omega⟩ : Fin N) = t := Fin.ext (by simp only; omega)
        have := congrFun H' ⟨t - p, by omega⟩
        simp only [Fin.init, win, winIdx, Fin.val_castSucc] at this
        rw [e] at this; exact this
      · exact H t hin
    · intro H
      refine ⟨fun t ht => H t (by omega), ?_⟩
      funext i
      simp only [Fin.init, win, winIdx]
      exact H _ (by simp)
  by_cases H : Agree (p + q) 2 f g
  · obtain ⟨H1, H2⟩ := key.2 H
    rw [if_pos H1, if_pos H2, if_pos H, if_pos (Subsingleton.elim _ _)]
    rfl
  · rw [if_neg H]
    split_ifs with H1 H2
    · exact absurd (key.1 ⟨H1, H2⟩) H
    · rfl
    · rfl

/-- The crossing on the last two strands of a window is the crossing on those two strands. -/
theorem opAt_Xlast {N p q r : ℕ} (h : p + (q + 2) ≤ N) (h' : r + 2 ≤ N) (hr : r = p + q) :
    opAt p h (Xlast A B q) = opAt r h' (Xlast A B 0) := by
  rw [Xlast, Xlast, opAt_add, opAt_add, opAt_smul, opAt_smul, opAt_smul, opAt_smul, opAt_one, opAt_one,
    opAt_eLast A h h' hr]

/-- `e` on the last two strands, as a window. -/
theorem eLast_eq_opAt (n : ℕ) : eLast A n = opAt n (le_refl (n + 2)) (eLast A 0) := by
  rw [← opAt_eLast A (N := n + 2) (p := 0) (q := n) (r := n) (by omega) (le_refl _) (by omega), opAt_zero_self]

theorem cupP_mul_capP (i : ℕ) : ∀ n (hi : i ≤ n),
    cupP A n i * capP A n i = opAt i (show i + 2 ≤ n + 2 by omega) (eLast A 0)
  | 0, hi => by
    obtain rfl : i = 0 := by omega
    exact eLast_eq_opAt A 0
  | n + 1, hi => by
    by_cases hin : i ≤ n
    · rw [cupP_succ_of_le A n i hin, capP_succ_of_le A n i hin, ← wrM_mul, cupP_mul_capP i n hin, wrM_opAt]
    · obtain rfl : i = n + 1 := by omega
      rw [cupP_self, capP_self]
      exact eLast_eq_opAt A (n + 1)

/-! ### The identification with `tensorCat` -/

open JonesRec.TLC in
/-- The letter `e_{i+1}` of `tensorCat` is `e` on the window of strands `i, i + 1`. -/
theorem tensorCat_e_val (hA : A ≠ 0) (N i : ℕ) (h : i + 2 ≤ N) :
    ((tensorCat A hA).e N (i + 1)).1 = opAt i h (eLast A 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rw [TLCat.e_eq _ n i (by omega)]
  exact cupP_mul_capP A i n (by omega)

open JonesRec.TLC in
/-- The crossing `X_{i+1} = B · 1 + B⁻¹ · e_{i+1}` of `tensorCat` is `Xlast` on the window `i, i + 1`. -/
theorem tensorCat_X_val (hA : A ≠ 0) (N i : ℕ) (h : i + 2 ≤ N) :
    ((tensorCat A hA).X B N (i + 1)).1 = opAt i h (Xlast A B 0) := by
  show B • (1 : M K N N) + B⁻¹ • ((tensorCat A hA).e N (i + 1)).1 = _
  rw [tensorCat_e_val A hA N i h, Xlast, opAt_add, opAt_smul, opAt_smul, opAt_one]

open JonesRec.TLC in
/-- **`sOver` in the tensor model:** strand `p` passing right over the `b` strands after it is `S b` on the window
`p, …, p + b`. -/
theorem tensorCat_sOver_val (hA : A ≠ 0) (N p : ℕ) : ∀ (b : ℕ) (h : p + (b + 1) ≤ N),
    ((tensorCat A hA).sOver B N p b).1 = opAt p h (S A B b)
  | 0, h => by
    show (1 : M K N N) = _
    rw [S, opAt_one]
  | b + 1, h => by
    show ((tensorCat A hA).X B N (p + b + 1)).1 * ((tensorCat A hA).sOver B N p b).1 = _
    rw [tensorCat_X_val A B hA N (p + b) (by omega), tensorCat_sOver_val hA N p b (by omega), S, ← opAt_mul,
      opAt_Xlast A B h (by omega) rfl, opAt_wrM]

open JonesRec.TLC in
/-- **`sLeft` in the tensor model:** strand `p + a` passing left over the `a` strands before it is `L a` on the
window `p, …, p + a`. -/
theorem tensorCat_sLeft_val (hA : A ≠ 0) (N p : ℕ) : ∀ (a : ℕ) (h : p + (a + 1) ≤ N),
    ((tensorCat A hA).sLeft B N p a).1 = opAt p h (L A B a)
  | 0, h => by
    show (1 : M K N N) = _
    rw [L, opAt_one]
  | a + 1, h => by
    show ((tensorCat A hA).sLeft B N p a).1 * ((tensorCat A hA).X B N (p + a + 1)).1 = _
    rw [tensorCat_X_val A B hA N (p + a) (by omega), tensorCat_sLeft_val hA N p a (by omega), L, ← opAt_mul,
      opAt_Xlast A B h (by omega) rfl, opAt_wrM]

/-! ### Vectors with a factor on the window -/

section Place
variable {N : ℕ} (p : ℕ) {m : ℕ} (h : p + m ≤ N)

/-- `φ` depends only on the strands off the window `p, …, p + m - 1`. -/
def OffWin (p m : ℕ) (φ : (Fin N → Fin 2) → K) : Prop := ∀ f g, Agree p m f g → φ f = φ g

/-- The vector `f ↦ φ f · w (win f)`: the factor `w` on the window times `φ`; when `φ` depends only on the other
strands (`OffWin`), it is `x ⊗ w ⊗ z` for `φ = x ⊗ z`. -/
def place (φ : (Fin N → Fin 2) → K) (w : V K m) : V K N := fun f => φ f * w (win p h f)

theorem place_add (φ : (Fin N → Fin 2) → K) (v w : V K m) :
    place p h φ (v + w) = place p h φ v + place p h φ w := by
  funext f; simp only [place, Pi.add_apply]; ring

theorem place_sub (φ : (Fin N → Fin 2) → K) (v w : V K m) :
    place p h φ (v - w) = place p h φ v - place p h φ w := by
  funext f; simp only [place, Pi.sub_apply]; ring

theorem place_smul (φ : (Fin N → Fin 2) → K) (c : K) (w : V K m) :
    place p h φ (c • w) = c • place p h φ w := by
  funext f; simp only [place, Pi.smul_apply, smul_eq_mul]; ring

theorem place_zero (φ : (Fin N → Fin 2) → K) : place p h φ (0 : V K m) = 0 := by
  funext f; simp [place]

/-- **Whiskering:** an operator on the window acts on the window factor. -/
theorem opAt_mulVec_place {φ : (Fin N → Fin 2) → K} (hφ : OffWin p m φ) (x : M K m m) (w : V K m) :
    opAt p h x *ᵥ place p h φ w = place p h φ (x *ᵥ w) := by
  funext f
  simp only [mulVec, dotProduct, opAt, place, ite_mul, zero_mul]
  rw [sum_agree p h f]
  simp only [win_setWin]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [← hφ f _ (agree_setWin p h f g')]
  ring

end Place

open JonesRec.TLC in
theorem tensorCat_sOver_mulVec_place (hA : A ≠ 0) {N : ℕ} (p b : ℕ) (h : p + (b + 1) ≤ N)
    {φ : (Fin N → Fin 2) → K} (hφ : OffWin p (b + 1) φ) (w : V K (b + 1)) :
    ((tensorCat A hA).sOver B N p b).1 *ᵥ place p h φ w = place p h φ (S A B b *ᵥ w) := by
  rw [tensorCat_sOver_val A B hA N p b h, opAt_mulVec_place p h hφ]

open JonesRec.TLC in
theorem tensorCat_sLeft_mulVec_place (hA : A ≠ 0) {N : ℕ} (p a : ℕ) (h : p + (a + 1) ≤ N)
    {φ : (Fin N → Fin 2) → K} (hφ : OffWin p (a + 1) φ) (w : V K (a + 1)) :
    ((tensorCat A hA).sLeft B N p a).1 *ᵥ place p h φ w = place p h φ (L A B a *ᵥ w) := by
  rw [tensorCat_sLeft_val A B hA N p a h, opAt_mulVec_place p h hφ]

/-! ### The eight passes at a position of `tensorCat` -/

section At
open JonesRec.TLC
variable (hA : A ≠ 0) {N : ℕ} (p n : ℕ) (h : p + (n + 1) ≤ N) {φ : (Fin N → Fin 2) → K}
  (hφ : OffWin p (n + 1) φ) (j : ℕ)
include hA hφ

theorem sOver_pos_zero_at :
    ((tensorCat A hA).sOver A N p n).1 *ᵥ place p h φ (pre 0 (u A n j)) =
      (A ^ n / A ^ (2 * j)) • place p h φ (tens (u A n j) 0) := by
  rw [tensorCat_sOver_mulVec_place A A hA p n h hφ, sOver_pos_zero A hA, place_smul]

theorem sOver_pos_one_at :
    ((tensorCat A hA).sOver A N p n).1 *ᵥ place p h φ (pre 1 (u A n j)) =
      (A ^ (2 * j) / A ^ n) • place p h φ (tens (u A n j) 1) +
      (A ^ (2 * j) * (A ^ (2 * (j + 1)) - (A ^ (2 * (j + 1)))⁻¹) / A ^ n) • place p h φ (tens (u A n (j + 1)) 0) := by
  rw [tensorCat_sOver_mulVec_place A A hA p n h hφ, sOver_pos_one A hA, place_add, place_smul, place_smul]

theorem sOver_neg_zero_at :
    ((tensorCat A hA).sOver A⁻¹ N p n).1 *ᵥ place p h φ (pre 0 (u A n j)) =
      (A ^ (2 * j) / A ^ n) • place p h φ (tens (u A n j) 0) -
      (if j = 0 then 0 else
        ((A ^ (4 * (n + 1)) / A ^ (4 * j) - 1) / A ^ n) • place p h φ (tens (u A n (j - 1)) 1)) := by
  rw [tensorCat_sOver_mulVec_place A A⁻¹ hA p n h hφ, sOver_neg_zero A hA, place_sub, place_smul]
  split_ifs
  · rw [place_zero]
  · rw [place_smul]

theorem sOver_neg_one_at :
    ((tensorCat A hA).sOver A⁻¹ N p n).1 *ᵥ place p h φ (pre 1 (u A n j)) =
      (A ^ n / A ^ (2 * j)) • place p h φ (tens (u A n j) 1) := by
  rw [tensorCat_sOver_mulVec_place A A⁻¹ hA p n h hφ, sOver_neg_one A hA, place_smul]

theorem sLeft_pos_zero_at :
    ((tensorCat A hA).sLeft A N p n).1 *ᵥ place p h φ (tens (u A n j) 0) =
      (A ^ n / A ^ (2 * j)) • place p h φ (pre 0 (u A n j)) +
      (if j = 0 then 0 else
        ((A ^ (4 * (n + 1)) / A ^ (4 * j) - 1) / A ^ (n + 2)) • place p h φ (pre 1 (u A n (j - 1)))) := by
  rw [tensorCat_sLeft_mulVec_place A A hA p n h hφ, (sLeft_pos A hA n j).1, place_add, place_smul]
  split_ifs
  · rw [place_zero]
  · rw [place_smul]

theorem sLeft_pos_one_at :
    ((tensorCat A hA).sLeft A N p n).1 *ᵥ place p h φ (tens (u A n j) 1) =
      (A ^ (2 * j) / A ^ n) • place p h φ (pre 1 (u A n j)) := by
  rw [tensorCat_sLeft_mulVec_place A A hA p n h hφ, (sLeft_pos A hA n j).2, place_smul]

theorem sLeft_neg_zero_at :
    ((tensorCat A hA).sLeft A⁻¹ N p n).1 *ᵥ place p h φ (tens (u A n j) 0) =
      (A ^ (2 * j) / A ^ n) • place p h φ (pre 0 (u A n j)) := by
  rw [tensorCat_sLeft_mulVec_place A A⁻¹ hA p n h hφ, (sLeft_neg A hA n j).1, place_smul]

theorem sLeft_neg_one_at :
    ((tensorCat A hA).sLeft A⁻¹ N p n).1 *ᵥ place p h φ (tens (u A n j) 1) =
      (A ^ n / A ^ (2 * j)) • place p h φ (pre 1 (u A n j)) -
      ((A ^ (4 * (j + 1)) - 1) / A ^ n) • place p h φ (pre 0 (u A n (j + 1))) := by
  rw [tensorCat_sLeft_mulVec_place A A⁻¹ hA p n h hφ, (sLeft_neg A hA n j).2, place_sub, place_smul, place_smul]

end At

end JonesRec.Recon.Coeff

#print axioms JonesRec.Recon.Coeff.sOver_pos_zero
#print axioms JonesRec.Recon.Coeff.sOver_pos_one
#print axioms JonesRec.Recon.Coeff.sOver_neg_zero
#print axioms JonesRec.Recon.Coeff.sOver_neg_one
#print axioms JonesRec.Recon.Coeff.sLeft_pos
#print axioms JonesRec.Recon.Coeff.sLeft_neg
#print axioms JonesRec.Recon.Coeff.tensorCat_X_val
#print axioms JonesRec.Recon.Coeff.tensorCat_sOver_val
#print axioms JonesRec.Recon.Coeff.tensorCat_sLeft_val
#print axioms JonesRec.Recon.Coeff.opAt_mulVec_place
#print axioms JonesRec.Recon.Coeff.tensorCat_sOver_mulVec_place
#print axioms JonesRec.Recon.Coeff.tensorCat_sLeft_mulVec_place
#print axioms JonesRec.Recon.Coeff.sOver_pos_zero_at
#print axioms JonesRec.Recon.Coeff.sOver_pos_one_at
#print axioms JonesRec.Recon.Coeff.sOver_neg_zero_at
#print axioms JonesRec.Recon.Coeff.sOver_neg_one_at
#print axioms JonesRec.Recon.Coeff.sLeft_pos_zero_at
#print axioms JonesRec.Recon.Coeff.sLeft_pos_one_at
#print axioms JonesRec.Recon.Coeff.sLeft_neg_zero_at
#print axioms JonesRec.Recon.Coeff.sLeft_neg_one_at
