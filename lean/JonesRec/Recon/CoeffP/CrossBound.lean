import JonesRec.Recon.CoeffP.QBinom

/-!
# The oriented crossing bound, at the coefficient level

The crossing step of the sharp plat coefficient bound.  A cabled crossing of two blocks of colour `n` acts on the
tensor product of q-symmetric vectors `u_i ⊗ u_j` (`Coeff/Pass.lean`).  In a plat each block runs up or down along
the knot, and the block at index `m` is weighed by
`γ_up(m) = √C(n, m)` and `γ_down(m) = |G(n, m)| / √C(n, m)` (`gw`; `G = gb t` with `t = A⁴`, `QBinom.lean`),
so that a cup costs `n + 1` and a cap at most `1`.  The plain Γ-norm estimate of `Coeff/Norm.lean` peels one strand
at a time; that works when the down cable stays a whole block, but not for the mixed and down–down orientations,
since splitting a down cable costs ratios `[n-j]/[n]`, which are unbounded near roots of unity.  This file bounds
each crossing directly from the moduli of its coefficients instead.

* **The coefficient hypothesis.**  Suppose the positive cabled crossing sends `u_i ⊗ u_j` to
  `Σ_k c_k u_{j+k} ⊗ u_{i-k}` with
  `|c_k| = |Π_{s=1}^{k} (t^s - 1)| · |G(n-i+k, k)| · |G(j+k, k)|`, and the negative one sends it to
  `Σ_k c_k u_{j-k} ⊗ u_{i+k}` with `|c_k| = |Π_{s=1}^{k} (t^s - 1)| · |G(i+k, k)| · |G(n-j+k, k)|`.  This is the
  hypothesis `hc` of the two headlines.  It is not proved in this file: it is the explicit coefficient formula of the
  cabled crossing, to be proved in the tensor model.
* `cross_term_sq_le`, `cross_term_le`: **each term is at most `2^k C(n, k)`** times the input weight, for all four
  orientation pairs.  One q-binomial absorbs the q-factorial, `|Π_{s≤k} (t^s - 1) G(x, k)| ≤ 2^k`
  (`norm_qfac_gb_le`, from the falling product `gb_mul_qfac`).  The other is at most its binomial (`norm_gb_le`).
  The q-exchanges `gb_exch_left`, `gb_exch_right` move the down weights across, and the classical exchanges
  (`choose_exch_left`, `choose_exch_right`) reduce the ratio of weights to products such as
  `C(n-i+k, k) C(n, i-k) ≤ C(n, k) C(n, i)`.  The proof compares squares, so no Cauchy–Schwarz is needed.
* `cross_bound_pos`: summing, `Σ_k |c_k| γ_{o₁}(i-k) γ_{o₂}(j+k) ≤ 3^n γ_{o₁}(i) γ_{o₂}(j)`, since
  `Σ_k 2^k C(n, k) = 3^n` (`sum_two_pow_choose_le`).
* `cross_bound_neg`: the negative crossing is the positive one at `(n - i, n - j)`, the weights being symmetric under
  `m ↦ n - m` (`gw_symm`).

No genericity is assumed: the bounds hold at every `t` on the unit circle, roots of unity included.

**Headlines.** `cross_term_sq_le`, `cross_term_le`, `cross_bound_pos`, `cross_bound_neg`.
-/

namespace JonesRec.Recon.CoeffP

section CrossBound

/-- The classical exchanges: `C(n, i) C(i, k) = C(n, i-k) C(n-i+k, k)` and `C(n, j+k) C(j+k, k) = C(n, j) C(n-j, k)`. -/
theorem choose_exch_left {n i k : ℕ} (hk : k ≤ i) (hi : i ≤ n) :
    n.choose (i - k) * (n - i + k).choose k = n.choose i * i.choose k := by
  have e1 : n.choose (i - k) = n.choose (n - i + k) := by
    rw [← Nat.choose_symm (show i - k ≤ n by omega)]; congr 1; omega
  have e2 : (n - k).choose (n - i) = (n - k).choose (i - k) := by
    rw [← Nat.choose_symm (show i - k ≤ n - k by omega)]; congr 1; omega
  rw [e1, Nat.choose_mul (show k ≤ n - i + k by omega), Nat.choose_mul hk, show n - i + k - k = n - i by omega, e2]

theorem choose_exch_right {n j k : ℕ} (hjk : j + k ≤ n) :
    n.choose (j + k) * (j + k).choose k = n.choose j * (n - j).choose k := by
  have e1 : n.choose j = n.choose (n - j) := (Nat.choose_symm (show j ≤ n by omega)).symm
  have e2 : (n - k).choose (n - j - k) = (n - k).choose j := by
    rw [← Nat.choose_symm (show j ≤ n - k by omega)]; congr 1; omega
  rw [Nat.choose_mul (show k ≤ j + k by omega), show j + k - k = j by omega, e1,
    Nat.choose_mul (show k ≤ n - j by omega), e2]

/-- `Σ_{k ≤ K} 2^k C(n, k) ≤ 3^n`. -/
theorem sum_two_pow_choose_le (n K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k * (n.choose k : ℝ) ≤ 3 ^ n := by
  have h3 : (3 : ℝ) ^ n = ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (n.choose k : ℝ) := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, add_pow]
    refine Finset.sum_congr rfl fun k _ => by simp
  rw [h3]
  have hsub : ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k * (n.choose k : ℝ) ≤
      ∑ k ∈ Finset.range (K + 1 + (n + 1)), (2 : ℝ) ^ k * (n.choose k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) (fun k _ _ => by positivity)
  refine hsub.trans (le_of_eq ?_)
  rw [add_comm (K + 1), Finset.sum_range_add]
  have : ∑ x ∈ Finset.range (K + 1), (2 : ℝ) ^ (n + 1 + x) * (n.choose (n + 1 + x) : ℝ) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [this, add_zero]

variable {t : ℂ} (ht : ‖t‖ = 1)
include ht

/-- **The q-part of a crossing coefficient**: `|Π_{s=1}^{k} (t^s - 1) · G(x, k)| ≤ 2^k` at `|t| = 1`. -/
theorem norm_qfac_gb_le (x k : ℕ) : ‖qfac t k‖ * ‖gb t x k‖ ≤ 2 ^ k := by
  rw [← norm_mul, mul_comm, gb_mul_qfac]
  refine (Finset.norm_prod_le _ _).trans ?_
  calc ∏ s ∈ Finset.range k, ‖t ^ (x - s) - 1‖ ≤ ∏ _s ∈ Finset.range k, (2 : ℝ) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun s _ => by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_pow, ht, one_pow, norm_one]; norm_num
    _ = 2 ^ k := by rw [Finset.prod_const, Finset.card_range]

omit ht in
/-- Four nonnegative factors. -/
theorem mul4_le {a b c d A B C D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : a ≤ A)
    (h2 : b ≤ B) (h3 : c ≤ C) (h4 : d ≤ D) : a * b * c * d ≤ A * B * C * D := by
  have hA := ha.trans h1; have hB := hb.trans h2; have hC := hc.trans h3
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hb hA) h3 hc (mul_nonneg hA hB)) h4 hd
    (mul_nonneg (mul_nonneg hA hB) hC)

/-- The Γ-weight of a strand block of colour `n` at index `m`: `√C(n, m)` going up (`o = false`), and
`|G(n, m)| / √C(n, m)` going down (`o = true`). -/
noncomputable def gw (t : ℂ) (n : ℕ) (o : Bool) (m : ℕ) : ℝ :=
  if o then ‖gb t n m‖ / Real.sqrt (n.choose m) else Real.sqrt (n.choose m)

omit ht in
theorem gw_nonneg (t : ℂ) (n : ℕ) (o : Bool) (m : ℕ) : 0 ≤ gw t n o m := by
  unfold gw; split_ifs <;> positivity

omit ht in
theorem gw_sq (t : ℂ) {n m : ℕ} (o : Bool) : gw t n o m ^ 2 =
    if o then ‖gb t n m‖ ^ 2 / (n.choose m : ℝ) else (n.choose m : ℝ) := by
  unfold gw
  split_ifs
  · rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  · rw [Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **One term of an oriented crossing, squared.**  The term `k` of the positive cabled crossing on `u_i ⊗ u_j`
has modulus `|Π_{s≤k} (t^s - 1)| |G(n-i+k, k)| |G(j+k, k)|` (the hypothesis of `cross_bound_pos`).  Whatever the
orientations `o₁` (cable `i`) and `o₂` (cable `j`), the term with its Γ-weights is at most `2^k C(n, k)` times the
input weight. -/
theorem cross_term_sq_le (o1 o2 : Bool) {n i j k : ℕ} (hki : k ≤ i) (hi : i ≤ n) (hjk : j + k ≤ n) :
    (‖qfac t k‖ * ‖gb t (n - i + k) k‖ * ‖gb t (j + k) k‖) ^ 2 * (gw t n o1 (i - k) ^ 2 * gw t n o2 (j + k) ^ 2) ≤
      (2 ^ k * (n.choose k : ℝ)) ^ 2 * (gw t n o1 i ^ 2 * gw t n o2 j ^ 2) := by
  set Q := ‖qfac t k‖
  set g1 := ‖gb t (n - i + k) k‖
  set g2 := ‖gb t (j + k) k‖
  set h1 := ‖gb t i k‖
  set h2 := ‖gb t (n - j) k‖
  have hQ := norm_nonneg (qfac t k)
  have hg1 := norm_nonneg (gb t (n - i + k) k)
  have hg2 := norm_nonneg (gb t (j + k) k)
  have hh1 := norm_nonneg (gb t i k)
  have hh2 := norm_nonneg (gb t (n - j) k)
  have q1 : Q * g1 ≤ 2 ^ k := norm_qfac_gb_le ht _ _
  have q2 : Q * g2 ≤ 2 ^ k := norm_qfac_gb_le ht _ _
  have q3 : Q * h1 ≤ 2 ^ k := norm_qfac_gb_le ht _ _
  have q4 : Q * h2 ≤ 2 ^ k := norm_qfac_gb_le ht _ _
  have cg1 : g1 ≤ ((n - i + k).choose k : ℝ) := norm_gb_le ht _ _
  have cg2 : g2 ≤ ((j + k).choose k : ℝ) := norm_gb_le ht _ _
  have ch1 : h1 ≤ (i.choose k : ℝ) := norm_gb_le ht _ _
  have ch2 : h2 ≤ ((n - j).choose k : ℝ) := norm_gb_le ht _ _
  -- the classical exchanges, as real inequalities against `C(n, k)`
  have ckl : ((n - i + k).choose k : ℝ) * (n.choose (i - k) : ℝ) ≤ (n.choose k : ℝ) * (n.choose i : ℝ) := by
    have e := choose_exch_left hki hi
    have l := Nat.choose_le_choose k (show i ≤ n from hi)
    exact_mod_cast (show (n - i + k).choose k * n.choose (i - k) ≤ n.choose k * n.choose i by nlinarith)
  have ckl' : (i.choose k : ℝ) * (n.choose i : ℝ) ≤ (n.choose k : ℝ) * (n.choose (i - k) : ℝ) := by
    have e := choose_exch_left hki hi
    have l := Nat.choose_le_choose k (show n - i + k ≤ n by omega)
    exact_mod_cast (show i.choose k * n.choose i ≤ n.choose k * n.choose (i - k) by nlinarith)
  have ckr : ((j + k).choose k : ℝ) * (n.choose (j + k) : ℝ) ≤ (n.choose k : ℝ) * (n.choose j : ℝ) := by
    have e := choose_exch_right hjk
    have l := Nat.choose_le_choose k (show n - j ≤ n by omega)
    exact_mod_cast (show (j + k).choose k * n.choose (j + k) ≤ n.choose k * n.choose j by nlinarith)
  have ckr' : ((n - j).choose k : ℝ) * (n.choose j : ℝ) ≤ (n.choose k : ℝ) * (n.choose (j + k) : ℝ) := by
    have e := choose_exch_right hjk
    have l := Nat.choose_le_choose k (show j + k ≤ n from hjk)
    exact_mod_cast (show (n - j).choose k * n.choose j ≤ n.choose k * n.choose (j + k) by nlinarith)
  -- the q-exchanges, in modulus
  have el : ‖gb t n (i - k)‖ * g1 = ‖gb t n i‖ * h1 := by rw [← norm_mul, ← norm_mul, gb_exch_left t hki hi]
  have er : ‖gb t n (j + k)‖ * g2 = ‖gb t n j‖ * h2 := by rw [← norm_mul, ← norm_mul, gb_exch_right t hjk]
  have p1 : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hi
  have p2 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have p3 : (0 : ℝ) < n.choose (i - k) := by exact_mod_cast Nat.choose_pos (by omega)
  have p4 : (0 : ℝ) < n.choose (j + k) := by exact_mod_cast Nat.choose_pos hjk
  have c1 := Nat.cast_nonneg (α := ℝ) ((n - i + k).choose k)
  have c2 := Nat.cast_nonneg (α := ℝ) ((j + k).choose k)
  set Gi := ‖gb t n i‖
  set Gj := ‖gb t n j‖
  set Gik := ‖gb t n (i - k)‖
  set Gjk := ‖gb t n (j + k)‖
  set Ci := (n.choose i : ℝ)
  set Cj := (n.choose j : ℝ)
  set Cik := (n.choose (i - k) : ℝ)
  set Cjk := (n.choose (j + k) : ℝ)
  set Ck := (n.choose k : ℝ)
  simp only [gw_sq]
  cases o1 <;> cases o2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · -- UU
    have key : Q * g1 * (Q * g2) * (g1 * Cik) * (g2 * Cjk) ≤ 2 ^ k * 2 ^ k * (Ck * Ci) * (Ck * Cj) :=
      mul4_le (by positivity) (by positivity) (by positivity) (by positivity) q1 q2
        ((mul_le_mul_of_nonneg_right cg1 p3.le).trans ckl) ((mul_le_mul_of_nonneg_right cg2 p4.le).trans ckr)
    have e1 : (Q * g1 * g2) ^ 2 * (Cik * Cjk) = Q * g1 * (Q * g2) * (g1 * Cik) * (g2 * Cjk) := by ring
    have e2 : (2 ^ k * Ck) ^ 2 * (Ci * Cj) = 2 ^ k * 2 ^ k * (Ck * Ci) * (Ck * Cj) := by ring
    rw [e1, e2]; exact key
  · -- UD: cable `j` goes down
    have key : Q * g1 * (Q * h2) * (g1 * Cik) * (h2 * Cj) ≤ 2 ^ k * 2 ^ k * (Ck * Ci) * (Ck * Cjk) :=
      mul4_le (by positivity) (by positivity) (by positivity) (by positivity) q1 q4
        ((mul_le_mul_of_nonneg_right cg1 p3.le).trans ckl) ((mul_le_mul_of_nonneg_right ch2 p2.le).trans ckr')
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have e1 : (Q * g1 * g2) ^ 2 * (Cik * (Gjk ^ 2 * Cjk⁻¹)) * (Cjk * Cj) =
        Gj ^ 2 * (Q * g1 * (Q * h2) * (g1 * Cik) * (h2 * Cj)) := by
      have hv : Cjk⁻¹ * Cjk = 1 := inv_mul_cancel₀ p4.ne'
      linear_combination (Q ^ 2 * g1 ^ 2 * Cik * Cj * (Gjk * g2 + Gj * h2)) * er +
        (Q ^ 2 * g1 ^ 2 * g2 ^ 2 * Gjk ^ 2 * Cik * Cj) * hv
    have e2 : (2 ^ k * Ck) ^ 2 * (Ci * (Gj ^ 2 * Cj⁻¹)) * (Cjk * Cj) =
        Gj ^ 2 * (2 ^ k * 2 ^ k * (Ck * Ci) * (Ck * Cjk)) := by
      have hv : Cj⁻¹ * Cj = 1 := inv_mul_cancel₀ p2.ne'
      linear_combination ((2 ^ k * Ck) ^ 2 * Ci * Gj ^ 2 * Cjk) * hv
    refine le_of_mul_le_mul_right ?_ (mul_pos p4 p2)
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left key (by positivity)
  · -- DU: cable `i` goes down
    have key : Q * h1 * (Q * g2) * (h1 * Ci) * (g2 * Cjk) ≤ 2 ^ k * 2 ^ k * (Ck * Cik) * (Ck * Cj) :=
      mul4_le (by positivity) (by positivity) (by positivity) (by positivity) q3 q2
        ((mul_le_mul_of_nonneg_right ch1 p1.le).trans ckl') ((mul_le_mul_of_nonneg_right cg2 p4.le).trans ckr)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have e1 : (Q * g1 * g2) ^ 2 * (Gik ^ 2 * Cik⁻¹ * Cjk) * (Cik * Ci) =
        Gi ^ 2 * (Q * h1 * (Q * g2) * (h1 * Ci) * (g2 * Cjk)) := by
      have hv : Cik⁻¹ * Cik = 1 := inv_mul_cancel₀ p3.ne'
      linear_combination (Q ^ 2 * g2 ^ 2 * Ci * Cjk * (Gik * g1 + Gi * h1)) * el +
        (Q ^ 2 * g1 ^ 2 * g2 ^ 2 * Gik ^ 2 * Cjk * Ci) * hv
    have e2 : (2 ^ k * Ck) ^ 2 * (Gi ^ 2 * Ci⁻¹ * Cj) * (Cik * Ci) =
        Gi ^ 2 * (2 ^ k * 2 ^ k * (Ck * Cik) * (Ck * Cj)) := by
      have hv : Ci⁻¹ * Ci = 1 := inv_mul_cancel₀ p1.ne'
      linear_combination ((2 ^ k * Ck) ^ 2 * Gi ^ 2 * Cj * Cik) * hv
    refine le_of_mul_le_mul_right ?_ (mul_pos p3 p1)
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left key (by positivity)
  · -- DD
    have key : Q * h1 * (Q * h2) * (h1 * Ci) * (h2 * Cj) ≤ 2 ^ k * 2 ^ k * (Ck * Cik) * (Ck * Cjk) :=
      mul4_le (by positivity) (by positivity) (by positivity) (by positivity) q3 q4
        ((mul_le_mul_of_nonneg_right ch1 p1.le).trans ckl') ((mul_le_mul_of_nonneg_right ch2 p2.le).trans ckr')
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    have e1 : (Q * g1 * g2) ^ 2 * (Gik ^ 2 * Cik⁻¹ * (Gjk ^ 2 * Cjk⁻¹)) * (Cik * Ci * (Cjk * Cj)) =
        Gi ^ 2 * Gj ^ 2 * (Q * h1 * (Q * h2) * (h1 * Ci) * (h2 * Cj)) := by
      have hv1 : Cik⁻¹ * Cik = 1 := inv_mul_cancel₀ p3.ne'
      have hv2 : Cjk⁻¹ * Cjk = 1 := inv_mul_cancel₀ p4.ne'
      linear_combination (Q ^ 2 * Ci * Cj * (Gik * g1 * Gjk * g2 + Gi * h1 * Gj * h2) * Gjk * g2) * el +
        (Q ^ 2 * Ci * Cj * (Gik * g1 * Gjk * g2 + Gi * h1 * Gj * h2) * Gi * h1) * er +
        (Q ^ 2 * g1 ^ 2 * g2 ^ 2 * Gik ^ 2 * Gjk ^ 2 * Ci * Cj * Cjk⁻¹ * Cjk) * hv1 +
        (Q ^ 2 * g1 ^ 2 * g2 ^ 2 * Gik ^ 2 * Gjk ^ 2 * Ci * Cj) * hv2
    have e2 : (2 ^ k * Ck) ^ 2 * (Gi ^ 2 * Ci⁻¹ * (Gj ^ 2 * Cj⁻¹)) * (Cik * Ci * (Cjk * Cj)) =
        Gi ^ 2 * Gj ^ 2 * (2 ^ k * 2 ^ k * (Ck * Cik) * (Ck * Cjk)) := by
      have hv1 : Ci⁻¹ * Ci = 1 := inv_mul_cancel₀ p1.ne'
      have hv2 : Cj⁻¹ * Cj = 1 := inv_mul_cancel₀ p2.ne'
      linear_combination ((2 ^ k * Ck) ^ 2 * Gi ^ 2 * Gj ^ 2 * Cik * Cjk * Cj⁻¹ * Cj) * hv1 +
        ((2 ^ k * Ck) ^ 2 * Gi ^ 2 * Gj ^ 2 * Cik * Cjk) * hv2
    refine le_of_mul_le_mul_right ?_ (mul_pos (mul_pos p3 p1) (mul_pos p4 p2))
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left key (by positivity)

/-- One term of an oriented crossing: at most `2^k C(n, k)` times the input weight. -/
theorem cross_term_le (o1 o2 : Bool) {n i j k : ℕ} (hki : k ≤ i) (hi : i ≤ n) (hjk : j + k ≤ n) :
    ‖qfac t k‖ * ‖gb t (n - i + k) k‖ * ‖gb t (j + k) k‖ * (gw t n o1 (i - k) * gw t n o2 (j + k)) ≤
      2 ^ k * (n.choose k : ℝ) * (gw t n o1 i * gw t n o2 j) := by
  have h := cross_term_sq_le ht o1 o2 hki hi hjk
  have hl : 0 ≤ ‖qfac t k‖ * ‖gb t (n - i + k) k‖ * ‖gb t (j + k) k‖ * (gw t n o1 (i - k) * gw t n o2 (j + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (gw_nonneg _ _ _ _) (gw_nonneg _ _ _ _))
  have hr : 0 ≤ 2 ^ k * (n.choose k : ℝ) * (gw t n o1 i * gw t n o2 j) :=
    mul_nonneg (by positivity) (mul_nonneg (gw_nonneg _ _ _ _) (gw_nonneg _ _ _ _))
  refine (pow_le_pow_iff_left₀ hl hr two_ne_zero).1 ?_
  calc _ = (‖qfac t k‖ * ‖gb t (n - i + k) k‖ * ‖gb t (j + k) k‖) ^ 2 *
          (gw t n o1 (i - k) ^ 2 * gw t n o2 (j + k) ^ 2) := by ring
    _ ≤ (2 ^ k * (n.choose k : ℝ)) ^ 2 * (gw t n o1 i ^ 2 * gw t n o2 j ^ 2) := h
    _ = _ := by ring

/-- **The oriented crossing bound, positive crossing.**  If `X (u_i ⊗ u_j) = Σ_k c_k u_{j+k} ⊗ u_{i-k}` with
`|c_k| = |Π_{s≤k} (t^s - 1)| |G(n-i+k, k)| |G(j+k, k)|` (the cabled positive crossing, `t = A⁴`), then for every
pair of orientations the Γ-norm of the image is at most `3^n` times that of `u_i ⊗ u_j`:
`Σ_k |c_k| γ_{o₂}(j+k) γ_{o₁}(i-k) ≤ 3^n γ_{o₁}(i) γ_{o₂}(j)`, with `γ_up = √C(n, ·)` and
`γ_down = |G(n, ·)| / √C(n, ·)` (`gw`).  No genericity is needed. -/
theorem cross_bound_pos (o1 o2 : Bool) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (c : ℕ → ℂ)
    (hc : ∀ k, k ≤ i → j + k ≤ n → ‖c k‖ = ‖qfac t k‖ * ‖gb t (n - i + k) k‖ * ‖gb t (j + k) k‖) :
    ∑ k ∈ Finset.range (min i (n - j) + 1), ‖c k‖ * (gw t n o1 (i - k) * gw t n o2 (j + k)) ≤
      3 ^ n * (gw t n o1 i * gw t n o2 j) := by
  calc _ ≤ ∑ k ∈ Finset.range (min i (n - j) + 1), 2 ^ k * (n.choose k : ℝ) * (gw t n o1 i * gw t n o2 j) :=
        Finset.sum_le_sum fun k hk => by
          have hk' := Finset.mem_range.1 hk
          rw [hc k (by omega) (by omega)]
          exact cross_term_le ht o1 o2 (by omega) hi (by omega)
    _ = (∑ k ∈ Finset.range (min i (n - j) + 1), 2 ^ k * (n.choose k : ℝ)) * (gw t n o1 i * gw t n o2 j) := by
        rw [Finset.sum_mul]
    _ ≤ 3 ^ n * (gw t n o1 i * gw t n o2 j) :=
        mul_le_mul_of_nonneg_right (sum_two_pow_choose_le n _) (mul_nonneg (gw_nonneg _ _ _ _) (gw_nonneg _ _ _ _))

omit ht in
/-- The Γ-weights are symmetric under `m ↦ n - m`. -/
theorem gw_symm (t : ℂ) {n m : ℕ} (o : Bool) (hm : m ≤ n) : gw t n o (n - m) = gw t n o m := by
  unfold gw; rw [Nat.choose_symm hm, gb_symm t hm]

/-- **The oriented crossing bound, negative crossing**: `X⁻ (u_i ⊗ u_j) = Σ_k c_k u_{j-k} ⊗ u_{i+k}` with
`|c_k| = |Π_{s≤k} (t^s - 1)| |G(i+k, k)| |G(n-j+k, k)|`; it is the positive case at `(n - i, n - j)` (`gw_symm`). -/
theorem cross_bound_neg (o1 o2 : Bool) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (c : ℕ → ℂ)
    (hc : ∀ k, i + k ≤ n → k ≤ j → ‖c k‖ = ‖qfac t k‖ * ‖gb t (i + k) k‖ * ‖gb t (n - j + k) k‖) :
    ∑ k ∈ Finset.range (min (n - i) j + 1), ‖c k‖ * (gw t n o1 (i + k) * gw t n o2 (j - k)) ≤
      3 ^ n * (gw t n o1 i * gw t n o2 j) := by
  have h := cross_bound_pos ht o1 o2 (n := n) (i := n - i) (j := n - j) (by omega) (by omega) c (fun k hk1 hk2 => by
    rw [hc k (by omega) (by omega), show n - (n - i) + k = i + k by omega])
  rw [show n - (n - j) = j by omega, gw_symm t o1 hi, gw_symm t o2 hj] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun k hk => ?_) h
  have hk' := Finset.mem_range.1 hk
  rw [show n - i - k = n - (i + k) by omega, gw_symm t o1 (by omega : i + k ≤ n),
    show n - j + k = n - (j - k) by omega, gw_symm t o2 (by omega : j - k ≤ n)]

end CrossBound

end JonesRec.Recon.CoeffP

#print axioms JonesRec.Recon.CoeffP.cross_term_sq_le
#print axioms JonesRec.Recon.CoeffP.cross_term_le
#print axioms JonesRec.Recon.CoeffP.cross_bound_pos
#print axioms JonesRec.Recon.CoeffP.cross_bound_neg
