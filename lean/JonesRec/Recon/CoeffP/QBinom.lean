import JonesRec.Recon.Coeff.Pass

set_option linter.unusedSimpArgs false

/-!
# Gaussian binomials, and the cap on two q-symmetric blocks

The first layer of the sharp plat coefficient bound.  In a plat every cabled strand runs up or down along the knot,
and a block of colour `n` in the q-symmetric basis `u_j` of `Coeff/Pass.lean` is weighed by `√C(n, j)` going up and
by `|[n choose j]| / √C(n, j)` going down (`Coeff/CrossBound.lean`).  The q-binomials enter twice: as the cap on two
blocks, and in the coefficients of a cabled crossing.  This file supplies them.

* **Gaussian binomials** `gb t n k`, over any commutative ring, by Pascal's rule
  `G(n+1, k+1) = G(n, k) + t^{k+1} G(n, k+1)`:
  * `gb_ratio`: `(t^{k+1} - 1) G(n, k+1) = (t^{n-k} - 1) G(n, k)` (both sides vanish for `k ≥ n`);
  * `norm_gb_le`: `|G(n, k)| ≤ C(n, k)` at `|t| = 1`, over any normed field;
  * `gb_ne_zero`: over a field, `G(n, k) ≠ 0` for `k ≤ n` when `t^m ≠ 1` for `1 ≤ m ≤ n`.
* **q-factorials** `qfac t b = Π_{s=1}^{b} (t^s - 1)`: the falling product `gb_mul_qfac`
  `G(a, b) [b]! = Π_{s<b} (t^{a-s} - 1)` and `gb_fact` `G(a, b) [b]! [a-b]! = [a]!`.  Through `ℤ[X]`, where the
  q-factorials are nonzero (`qfac_X_ne_zero`), and evaluation (`eval_X_gb`), they give over every commutative ring:
  * `gb_symm`: `G(n, n - k) = G(n, k)`;
  * `gb_choose_mul`: `G(n, m) G(m, k) = G(n, k) G(n - k, m - k)`, the q-analogue of `Nat.choose_mul`;
  * the two exchanges the crossing bound uses, `gb_exch_left` `G(n, i-k) G(n-i+k, k) = G(n, i) G(i, k)` and
    `gb_exch_right` `G(n, j+k) G(j+k, k) = G(n, j) G(n-j, k)`.
* **The cap is a q-binomial** (`nestCap_u`).  `nestCap A n x y` pairs two blocks of `n` strands in the tensor model,
  strand `n - 1 - i` of the first with strand `i` of the second (the innermost pair first), with the cap tensor `C`
  of `TL/Tensor/Basic.lean`.  For `j + k = n`,
  `cap(u_j ⊗ u_k) = (-1)^k A^{n-2j} G_{A⁴}(n, j)`.
  At `|A| = 1` its modulus is `|[n choose j]|`, since `G_{A⁴}(n, j) = A^{2j(n-j)} [n choose j]`.  The induction
  peels the outer pair: the last-strand slices of `u` come from its recursion (`u_snoc_zero_fun`, `u_snoc_one_fun`),
  the first-strand slices are proved here (`u_cons_zero`, `u_cons_one`), and `nestCap` is bilinear
  (`nestCap_smul_left`, `nestCap_smul_right`).  The sign and the monomial were fitted numerically before the proof.

Not proved here: that `nestCap` is the cap of the plat engine (`capsOf`); that identification belongs to the plat
model of the bound.

**Headlines.** `gb_ratio`, `norm_gb_le`, `gb_ne_zero`, `gb_mul_qfac`, `gb_fact`, `gb_symm`, `gb_choose_mul`,
`gb_exch_left`, `gb_exch_right`, `nestCap_u`.
-/

namespace JonesRec.Recon.CoeffP
open JonesRec.Recon.Coeff JonesRec.TLC.Tensor Matrix

section Gauss
variable {K : Type*} [CommRing K] (t : K)

/-- The Gaussian binomial `G(n, k)` in `t`, by Pascal's rule `G(n+1, k+1) = G(n, k) + t^{k+1} G(n, k+1)`. -/
def gb : ℕ → ℕ → K
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gb n k + t ^ (k + 1) * gb n (k + 1)

@[simp] theorem gb_zero_right (n : ℕ) : gb t n 0 = 1 := by cases n <;> rfl
@[simp] theorem gb_zero_succ (k : ℕ) : gb t 0 (k + 1) = 0 := rfl
theorem gb_succ_succ (n k : ℕ) : gb t (n + 1) (k + 1) = gb t n k + t ^ (k + 1) * gb t n (k + 1) := rfl

theorem gb_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → gb t n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [gb_succ_succ, gb_eq_zero_of_lt (by omega : n < k), gb_eq_zero_of_lt (by omega : n < k + 1)]; ring

@[simp] theorem gb_self : ∀ n : ℕ, gb t n n = 1
  | 0 => rfl
  | n + 1 => by rw [gb_succ_succ, gb_self n, gb_eq_zero_of_lt t (by omega : n < n + 1)]; ring

/-- **The ratio identity** `(t^{k+1} - 1) G(n, k+1) = (t^{n-k} - 1) G(n, k)` (for `k ≥ n` both sides vanish). -/
theorem gb_ratio : ∀ (n k : ℕ), (t ^ (k + 1) - 1) * gb t n (k + 1) = (t ^ (n - k) - 1) * gb t n k
  | 0, k => by simp
  | n + 1, 0 => by
    have ih := gb_ratio n 0
    simp only [gb_zero_right, zero_add, pow_one, Nat.sub_zero, mul_one] at ih ⊢
    rw [gb_succ_succ, gb_zero_right]
    linear_combination t * ih
  | n + 1, k + 1 => by
    have i1 := gb_ratio n (k + 1)
    have i0 := gb_ratio n k
    rw [gb_succ_succ t n (k + 1), gb_succ_succ t n k]
    by_cases hk : k + 1 ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have e1 : k + 1 + m + 1 - (k + 1) = m + 1 := by omega
      have e2 : k + 1 + m - (k + 1) = m := by omega
      have e3 : k + 1 + m - k = m + 1 := by omega
      rw [e1]; rw [e2] at i1; rw [e3] at i0
      linear_combination (t ^ (k + 2)) * i1 + i0
    · have h0 : gb t n (k + 1) = 0 := gb_eq_zero_of_lt t (by omega)
      have h0' : gb t n (k + 2) = 0 := gb_eq_zero_of_lt t (by omega)
      have e : n + 1 - (k + 1) = 0 := by omega
      rw [e, h0, h0']; ring

/-- At `|t| = 1` the Gaussian binomial is at most the binomial coefficient in modulus. -/
theorem norm_gb_le {F : Type*} [NormedField F] {t : F} (ht : ‖t‖ = 1) : ∀ n k : ℕ, ‖gb t n k‖ ≤ n.choose k
  | _, 0 => by simp
  | 0, k + 1 => by simp
  | n + 1, k + 1 => by
    rw [gb_succ_succ, Nat.choose_succ_succ, Nat.cast_add]
    refine (norm_add_le _ _).trans (add_le_add (norm_gb_le ht n k) ?_)
    rw [norm_mul, norm_pow, ht, one_pow, one_mul]; exact norm_gb_le ht n (k + 1)

end Gauss

section GaussField
variable {K : Type*} [Field K] (t : K)

/-- Genericity: if `t^m ≠ 1` for `1 ≤ m ≤ n` then `G(n, k) ≠ 0` for `k ≤ n`. -/
theorem gb_ne_zero {n : ℕ} (ht : ∀ m, 1 ≤ m → m ≤ n → t ^ m ≠ 1) : ∀ k, k ≤ n → gb t n k ≠ 0
  | 0, _ => by simp
  | k + 1, hk => by
    intro h0
    have r := gb_ratio t n k
    rw [h0, mul_zero] at r
    rcases mul_eq_zero.1 r.symm with h | h
    · exact ht (n - k) (by omega) (by omega) (sub_eq_zero.1 h)
    · exact gb_ne_zero ht k (by omega) h

end GaussField

/-! ### q-factorials and the Gaussian-binomial identities, through `ℤ[X]` -/

section QIdent
open Polynomial

variable {K : Type*} [CommRing K]

/-- The q-factorial `Π_{s=1}^{b} (t^s - 1)`. -/
def qfac (t : K) (b : ℕ) : K := ∏ s ∈ Finset.range b, (t ^ (s + 1) - 1)

theorem gb_map {L : Type*} [CommRing L] (f : K →+* L) (t : K) : ∀ n k, f (gb t n k) = gb (f t) n k
  | _, 0 => by simp
  | 0, k + 1 => by simp
  | n + 1, k + 1 => by
    rw [gb_succ_succ, gb_succ_succ, map_add, map_mul, map_pow, gb_map f t n k, gb_map f t n (k + 1)]

/-- **The falling product**: `G(a, b) · Π_{s=1}^{b} (t^s - 1) = Π_{s<b} (t^{a-s} - 1)`. -/
theorem gb_mul_qfac (t : K) (a : ℕ) : ∀ b, gb t a b * qfac t b = ∏ s ∈ Finset.range b, (t ^ (a - s) - 1)
  | 0 => by simp [qfac]
  | b + 1 => by
    have ih := gb_mul_qfac t a b
    have r := gb_ratio t a b
    simp only [qfac, Finset.prod_range_succ] at ih ⊢
    linear_combination (t ^ (a - b) - 1) * ih + (∏ s ∈ Finset.range b, (t ^ (s + 1) - 1)) * r

theorem falling_mul_qfac (t : K) (a b : ℕ) (hb : b ≤ a) :
    (∏ s ∈ Finset.range b, (t ^ (a - s) - 1)) * qfac t (a - b) = qfac t a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [show m + b - b = m by omega, qfac, qfac, Finset.prod_range_add, mul_comm]
  congr 1
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun s hs => ?_
  have := Finset.mem_range.1 hs
  congr 2; omega

/-- `G(a, b) [b]! [a-b]! = [a]!` in q-factorials. -/
theorem gb_fact (t : K) (a b : ℕ) (hb : b ≤ a) : gb t a b * qfac t b * qfac t (a - b) = qfac t a := by
  rw [gb_mul_qfac, falling_mul_qfac t a b hb]

theorem qfac_X_ne_zero (b : ℕ) : qfac (X : ℤ[X]) b ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun s _ => ?_
  simpa using X_pow_sub_C_ne_zero (Nat.succ_pos s) (1 : ℤ)

theorem eval_X_gb (t : K) (n k : ℕ) : (eval₂RingHom (Int.castRingHom K) t) (gb X n k) = gb t n k := by
  rw [gb_map]; simp

/-- **Symmetry** `G(n, n - k) = G(n, k)`. -/
theorem gb_symm (t : K) {n k : ℕ} (hk : k ≤ n) : gb t n (n - k) = gb t n k := by
  have hX : gb (X : ℤ[X]) n (n - k) = gb X n k := by
    have h1 := gb_fact (X : ℤ[X]) n k hk
    have h2 := gb_fact (X : ℤ[X]) n (n - k) (by omega)
    rw [show n - (n - k) = k by omega] at h2
    refine mul_right_cancel₀ (mul_ne_zero (qfac_X_ne_zero k) (qfac_X_ne_zero (n - k))) ?_
    linear_combination h2 - h1
  rw [← eval_X_gb t, hX, eval_X_gb]

/-- **The q-analogue of `C(n, m) C(m, k) = C(n, k) C(n - k, m - k)`.** -/
theorem gb_choose_mul (t : K) {n m k : ℕ} (hk : k ≤ m) (hm : m ≤ n) :
    gb t n m * gb t m k = gb t n k * gb t (n - k) (m - k) := by
  have hX : gb (X : ℤ[X]) n m * gb X m k = gb X n k * gb X (n - k) (m - k) := by
    have h1 := gb_fact (X : ℤ[X]) m k hk
    have h2 := gb_fact (X : ℤ[X]) n m hm
    have h3 := gb_fact (X : ℤ[X]) (n - k) (m - k) (by omega)
    have h4 := gb_fact (X : ℤ[X]) n k (by omega)
    rw [show n - k - (m - k) = n - m by omega] at h3
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (qfac_X_ne_zero k) (qfac_X_ne_zero (m - k)))
      (qfac_X_ne_zero (n - m))) ?_
    linear_combination gb X n m * qfac X (n - m) * h1 + h2 - gb X n k * qfac X k * h3 - h4
  have := congrArg (eval₂RingHom (Int.castRingHom K) t) hX
  simpa only [map_mul, eval_X_gb] using this

/-- The two exchanges the crossing bound uses: `G(n, i-k) G(n-i+k, k) = G(n, i) G(i, k)` … -/
theorem gb_exch_left (t : K) {n i k : ℕ} (hk : k ≤ i) (hi : i ≤ n) :
    gb t n (i - k) * gb t (n - i + k) k = gb t n i * gb t i k := by
  rw [gb_choose_mul t hk hi, ← gb_symm t (show i - k ≤ n by omega), show n - (i - k) = n - i + k by omega,
    gb_choose_mul t (show k ≤ n - i + k by omega) (by omega), show n - i + k - k = n - i by omega,
    ← gb_symm t (show i - k ≤ n - k by omega), show n - k - (i - k) = n - i by omega]

/-- … and `G(n, j+k) G(j+k, k) = G(n, j) G(n-j, k)`. -/
theorem gb_exch_right (t : K) {n j k : ℕ} (hjk : j + k ≤ n) :
    gb t n (j + k) * gb t (j + k) k = gb t n j * gb t (n - j) k := by
  rw [gb_choose_mul t (show k ≤ j + k by omega) hjk, ← gb_symm t (show j ≤ n by omega),
    gb_choose_mul t (show k ≤ n - j by omega) (by omega), show j + k - k = j by omega,
    ← gb_symm t (show j ≤ n - k by omega), show n - k - j = n - j - k by omega]

end QIdent

/-! ### The cap on two q-symmetric blocks -/

section Cap
variable {K : Type*} [Field K] (A : K)

/-- The nested cap of two blocks of `n` strands: strand `n - 1 - i` of the first block is capped with strand `i` of
the second (the innermost pair first), with the cap tensor `C` of the tensor model. -/
def nestCap : (n : ℕ) → V K n → V K n → K
  | 0, x, y => x Fin.elim0 * y Fin.elim0
  | n + 1, x, y => ∑ a : Fin 2, ∑ b : Fin 2,
      C A a b * nestCap n (fun f => x (Fin.snoc f a)) (fun g => y (Fin.cons b g))

theorem nestCap_smul_left : ∀ (n : ℕ) (c : K) (x y : V K n), nestCap A n (c • x) y = c * nestCap A n x y
  | 0, c, x, y => by simp only [nestCap, Pi.smul_apply, smul_eq_mul]; ring
  | n + 1, c, x, y => by
    simp only [nestCap]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : (fun f => (c • x) (Fin.snoc f a)) = c • (fun f => x (Fin.snoc f a)) := rfl
    rw [this, nestCap_smul_left n]; ring

theorem nestCap_smul_right : ∀ (n : ℕ) (c : K) (x y : V K n), nestCap A n x (c • y) = c * nestCap A n x y
  | 0, c, x, y => by simp only [nestCap, Pi.smul_apply, smul_eq_mul]; ring
  | n + 1, c, x, y => by
    simp only [nestCap]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : (fun g => (c • y) (Fin.cons b g : Fin (n + 1) → Fin 2)) = c • (fun g => y (Fin.cons b g)) := rfl
    rw [this, nestCap_smul_right n]; ring

theorem nestCap_zero_left (n : ℕ) (y : V K n) : nestCap A n 0 y = 0 := by
  simpa using nestCap_smul_left A n 0 0 y

theorem nestCap_zero_right (n : ℕ) (x : V K n) : nestCap A n x 0 = 0 := by
  simpa using nestCap_smul_right A n 0 x 0

/-- The first-strand slices of `u_k`: a leading `0` is free. -/
theorem u_cons_zero : ∀ (n k : ℕ) (g : Fin n → Fin 2), u A (n + 1) k (Fin.cons 0 g) = u A n k g
  | 0, k, g => by
    have hg : (Fin.cons 0 g : Fin 1 → Fin 2) = Fin.snoc (Fin.elim0 : Fin 0 → Fin 2) 0 := by
      funext i; fin_cases i; rfl
    rw [hg, u_succ_snoc]
    rcases k with _ | k <;> simp [u]
  | n + 1, k, g => by
    rw [← Fin.snoc_init_self g, Fin.cons_snoc_eq_snoc_cons, u_succ_snoc, u_succ_snoc, u_cons_zero n k,
      u_cons_zero n (k - 1)]

/-- A leading `1` does not occur in `u_0`. -/
theorem u_cons_one_zero : ∀ (n : ℕ) (g : Fin n → Fin 2), u A (n + 1) 0 (Fin.cons 1 g) = 0
  | 0, g => by
    have hg : (Fin.cons 1 g : Fin 1 → Fin 2) = Fin.snoc (Fin.elim0 : Fin 0 → Fin 2) 1 := by
      funext i; fin_cases i; rfl
    rw [hg, u_succ_snoc]; simp
  | n + 1, g => by
    rw [← Fin.snoc_init_self g, Fin.cons_snoc_eq_snoc_cons, u_succ_snoc, u_cons_one_zero n]; simp

/-- … and a leading `1` passes the other `n` strands, `A^{2k} u_{k+1}(1 g) = A^{2n} u_k(g)`. -/
theorem u_cons_one : ∀ (n k : ℕ) (g : Fin n → Fin 2),
    A ^ (2 * k) * u A (n + 1) (k + 1) (Fin.cons 1 g) = A ^ (2 * n) * u A n k g
  | 0, k, g => by
    have hg : (Fin.cons 1 g : Fin 1 → Fin 2) = Fin.snoc (Fin.elim0 : Fin 0 → Fin 2) 1 := by
      funext i; fin_cases i; rfl
    rw [hg, u_succ_snoc]
    rcases k with _ | k <;> simp [u]
  | n + 1, k, g => by
    rw [← Fin.snoc_init_self g, Fin.cons_snoc_eq_snoc_cons, u_succ_snoc, u_succ_snoc]
    generalize Fin.init g = g'
    generalize g (Fin.last n) = c
    have ih0 := u_cons_one n k g'
    fin_cases c
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, zero_ne_one, add_zero]
      split_ifs <;> linear_combination (A ^ (2 * (k + 1))) * ih0 + 0 * ih0
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, zero_add, Nat.add_sub_cancel,
        Nat.add_one_ne_zero]
      rcases k with _ | k
      · simp [u_cons_one_zero]
      · have ih1 := u_cons_one n k g'
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        linear_combination A ^ 2 * ih1

/-- The slices of `u_k` at its first strand, as vectors. -/
theorem u_cons_zero_fun (n k : ℕ) : (fun g => u A (n + 1) k (Fin.cons 0 g)) = u A n k :=
  funext fun g => u_cons_zero A n k g

theorem u_cons_one_fun (hA : A ≠ 0) (n k : ℕ) :
    (fun g => u A (n + 1) (k + 1) (Fin.cons 1 g)) = (A ^ (2 * n) / A ^ (2 * k)) • u A n k := by
  funext g
  have e := u_cons_one A n k g
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination e

theorem u_snoc_zero_fun (n j : ℕ) : (fun f => u A (n + 1) j (Fin.snoc f 0)) = A ^ (2 * j) • u A n j := by
  funext f; simp [u_succ_snoc]

theorem u_snoc_one_fun (n j : ℕ) :
    (fun f => u A (n + 1) (j + 1) (Fin.snoc f 1)) = u A n j := by
  funext f; simp [u_succ_snoc]

theorem u_snoc_one_fun_zero (n : ℕ) : (fun f => u A (n + 1) 0 (Fin.snoc f 1)) = 0 := by
  funext f; simp [u_succ_snoc]

/-- **The cap on two q-symmetric blocks is a Gaussian binomial**:
`cap(u_j ⊗ u_k) = (-1)^k A^{n - 2j} G_{A⁴}(n, j)` for `j + k = n`.  At `|A| = 1` its modulus is that of the symmetric
q-binomial `[n choose j]`, since `G_{A⁴}(n, j) = A^{2j(n-j)} [n choose j]`. -/
theorem nestCap_u (hA : A ≠ 0) : ∀ (n j k : ℕ), j + k = n →
    nestCap A n (u A n j) (u A n k) = (-1) ^ k * A ^ n / A ^ (2 * j) * gb (A ^ 4) n j
  | 0, j, k, h => by
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := by omega
    simp [nestCap, u]
  | n + 1, j, k, h => by
    simp only [nestCap, Fin.sum_univ_two, C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one, zero_mul, zero_add, add_zero]
    rw [u_snoc_zero_fun, u_cons_zero_fun, nestCap_smul_left]
    rcases j with _ | j
    · -- `j = 0`, `k = n + 1`
      obtain rfl : k = n + 1 := by omega
      rw [u_snoc_one_fun_zero, nestCap_zero_left, u_cons_one_fun A hA, nestCap_smul_right, nestCap_u hA n 0 n (by omega)]
      simp only [gb_zero_right]
      field_simp
      ring
    · rw [u_snoc_one_fun]
      rcases k with _ | k
      · obtain rfl : n = j := by omega
        have hz : (fun g => u A (n + 1) 0 (Fin.cons 1 g)) = 0 := funext fun g => u_cons_one_zero A n g
        rw [hz, nestCap_zero_right, nestCap_u hA n n 0 (by omega), gb_succ_succ, gb_eq_zero_of_lt _ (by omega : n < n + 1)]
        field_simp
        ring
      · obtain rfl : n = j + 1 + k := by omega
        rw [u_cons_one_fun A hA, nestCap_smul_right, nestCap_u hA (j + 1 + k) (j + 1) k (by omega),
          nestCap_u hA (j + 1 + k) j (k + 1) (by omega), gb_succ_succ]
        field_simp
        ring

end Cap

end JonesRec.Recon.CoeffP

#print axioms JonesRec.Recon.CoeffP.gb_ratio
#print axioms JonesRec.Recon.CoeffP.norm_gb_le
#print axioms JonesRec.Recon.CoeffP.gb_ne_zero
#print axioms JonesRec.Recon.CoeffP.gb_mul_qfac
#print axioms JonesRec.Recon.CoeffP.gb_fact
#print axioms JonesRec.Recon.CoeffP.gb_symm
#print axioms JonesRec.Recon.CoeffP.gb_choose_mul
#print axioms JonesRec.Recon.CoeffP.gb_exch_left
#print axioms JonesRec.Recon.CoeffP.gb_exch_right
#print axioms JonesRec.Recon.CoeffP.nestCap_u
