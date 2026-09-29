import JonesRec.Recon.CoeffP.CrossBound
import JonesRec.Recon.Coeff.Sym

set_option linter.unusedSimpArgs false

/-!
# The coefficients of a cabled crossing on two q-symmetric blocks

The crossing step of the sharp plat coefficient bound needs the moduli of the coefficients of a cabled crossing in
the basis `u_i ⊗ u_j` of two q-symmetric blocks (`Coeff/Pass.lean`); `Coeff/CrossBound.lean` takes them as its
hypothesis `hc`.  This file computes the coefficients exactly in the tensor model `tensorCat A hA`, for every
`A ≠ 0`, both signs, and blocks of any sizes `r` (the block that moves right, over) and `n`; then it discharges
`hc`.  Write `t = A⁴`, `G = gb t` (`QBinom.lean`) and `Π_{s=1}^{k} (t^s - 1) = qfac t k`.

* **Formula (E), positive** (`Xab_place2_pos`).  The cabled crossing `Xab A` of an `r`-block over an `n`-block
  (`TL/Braid.lean`) sends `u_i ⊗ u_j` to `Σ_{k + a = i} c⁺_k u_{j+k} ⊗ u_a`, with (`cP`)
  `c⁺_k = A^{rn + 4ij + 2ki - 2rj - 2in - 2k(1 + r + j)} · Π_{s=1}^{k} (t^s - 1) · G(r - a, k) · G(j + k, k)`.
  In symmetric q-binomials `[m, k]` (`q = A²`) this is
  `A^{(r-2i)(n-2j) + k(k-1)} Π_{s=1}^{k} (A^{2s} - A^{-2s}) [r-i+k, k] [j+k, k]`.
* **Formula (E), negative** (`Xab_place2_neg`).  `Xab A⁻¹` sends `u_i ⊗ u_j` to `Σ_{k + b = j} c⁻_k u_b ⊗ u_{i+k}`,
  with (`cN`) `c⁻_k = (-1)^k A^{2rb + 2in + 2ki - rn - 4ij - 2kb} · Π_{s=1}^{k} (t^s - 1) · G(i + k, k) · G(n - b, k)`.
* Both hold for every `i, j` (for `i > r` or `j > n` both sides vanish), and on any window of any number of strands:
  the two blocks sit side by side on the strands `k, …, k + r + n - 1` of `N`, times any function `φ` of the other
  strands (`place2`, `OffWin`).  The sums are over the antidiagonals `k + a = i`, `k + b = j`, so no natural
  subtraction appears in the indices.  For equal colours the sums restrict to the ranges the crossing bound uses
  (`Xab_place2_pos_range`, `Xab_place2_neg_range`).
* **The proof** is by induction on `r`, peeling the last strand of the moving block (`Xab_succ`: it crosses first).
  The recursion `u_{r+1, i} = A^{2i} u_{r, i} ⊗ e₀ + u_{r, i-1} ⊗ e₁` splits the input.  The pass lemmas
  `sOver_pos_zero_at`, `sOver_pos_one_at` (resp. `sOver_neg_zero_at`, `sOver_neg_one_at`) move the peeled strand across
  the `n`-block.  The induction hypothesis then acts on the first `r + n` strands, with the peeled strand's bit put
  into `φ` (`bitAt`).  Matching the `e₀` and `e₁` parts of `u_{r+1}` on the output splits the antidiagonal sums
  (`Finset.Nat.sum_antidiagonal_succ`, `…_succ'`) into one boundary term and termwise identities.  These are the
  coefficient recursions `cP_e1`, `cP_e0_zero`, `cP_e0_succ`, `cN_e0`, `cN_e1_zero`, `cN_e1_succ`,
  `cN_e1_succ_zero`.  Each reduces to Pascal's rule (`gb_succ_succ`) or its dual (`gb_succ_succ'`) together with
  `gb_ratio`, which trades `(t^{k+1} - 1) G(m, k+1)` for `(t^{m-k} - 1) G(m, k)`.  Where a recursion fails at the
  edge (`a > r` or `b > n`) the output vector is zero (`u_eq_zero_of_lt`).
* **The moduli** (`norm_cP`, `norm_cN`): at `|A| = 1` the monomial and the sign have modulus `1`, so
  `|c⁺_k| = |Π (t^s - 1)| |G(r - a, k)| |G(j + k, k)|` and `|c⁻_k| = |Π (t^s - 1)| |G(i + k, k)| |G(n - b, k)|`.  For
  `r = n` these are exactly the hypotheses `hc` of `cross_bound_pos` and `cross_bound_neg` (`Coeff/CrossBound.lean`),
  so the oriented crossing bounds hold unconditionally for the coefficients of the cabled crossing
  (`cross_bound_pos_E`, `cross_bound_neg_E`): `Σ_k |c_k| γ γ ≤ 3^n γ_{o₁}(i) γ_{o₂}(j)` for all four orientation
  pairs, at every `A` on the unit circle, roots of unity included.

Both formulas were checked numerically in the tensor model before the proof, on all `r, n ≤ 4` with `r + n ≤ 7`,
including `i > r` and `j > n`; so were the seven coefficient recursions.

Not done here: the Γ-norm of a whole plat state (the multi-cable Sym-coefficient model, the caps and cups, and the
merge along the component); these are later layers of the sharp plat bound.

**Headlines.** `Xab_place2_pos`, `Xab_place2_neg`, `Xab_place2_pos_range`, `Xab_place2_neg_range`, `norm_cP`,
`norm_cN`, `cross_bound_pos_E`, `cross_bound_neg_E`.
-/

namespace JonesRec.Recon.CoeffP
open JonesRec.Recon.Coeff JonesRec.TLC.Tensor Matrix

section Scalars
variable {K : Type*} [Field K] (A : K)

/-- **The coefficient of the positive cabled crossing** (formula (E)): the coefficient of `u_{j+k} ⊗ u_a` in the
image of `u_{a+k} ⊗ u_j` under the `r`-block crossing over the `n`-block,
`A^{rn + 4(a+k)j + 2k(a+k)} / A^{2rj + 2(a+k)n + 2k + 2kr + 2kj} · Π_{s=1}^{k} (t^s - 1) · G(r - a, k) · G(j + k, k)`
with `t = A⁴`. -/
def cP (r n a j k : ℕ) : K :=
  A ^ (r * n + 4 * (a + k) * j + 2 * k * (a + k)) /
      A ^ (2 * r * j + 2 * (a + k) * n + 2 * k + 2 * k * r + 2 * k * j) *
    (qfac (A ^ 4) k * gb (A ^ 4) (r - a) k * gb (A ^ 4) (j + k) k)

/-- **The coefficient of the negative cabled crossing** (formula (E)): the coefficient of `u_b ⊗ u_{i+k}` in the
image of `u_i ⊗ u_{b+k}`,
`(-1)^k A^{2rb + 2in + 2ki} / A^{rn + 4i(b+k) + 2kb} · Π_{s=1}^{k} (t^s - 1) · G(i + k, k) · G(n - b, k)`. -/
def cN (r n i b k : ℕ) : K :=
  (-1) ^ k * (A ^ (2 * r * b + 2 * i * n + 2 * k * i) / A ^ (r * n + 4 * i * (b + k) + 2 * k * b)) *
    (qfac (A ^ 4) k * gb (A ^ 4) (i + k) k * gb (A ^ 4) (n - b) k)

/-- `[k+1]! = [k]! (t^{k+1} - 1)`. -/
theorem qfac_succ (t : K) (k : ℕ) : qfac t (k + 1) = qfac t k * (t ^ (k + 1) - 1) := by
  simp [qfac, Finset.prod_range_succ]

/-- **The dual Pascal rule** `G(m+1, k+1) = t^{m-k} G(m, k) + G(m, k+1)` (from `gb_ratio`). -/
theorem gb_succ_succ' (t : K) (m k : ℕ) : gb t (m + 1) (k + 1) = t ^ (m - k) * gb t m k + gb t m (k + 1) := by
  rw [gb_succ_succ]
  linear_combination gb_ratio t m k

variable {A} (hA : A ≠ 0)
include hA

/-- The `e₁` recursion: `c⁺_{r+1}(a+1, j, k) = A^{2j-n} c⁺_r(a, j, k)`. -/
theorem cP_e1 (r n a j k : ℕ) : cP A (r + 1) n (a + 1) j k = A ^ (2 * j) / A ^ n * cP A r n a j k := by
  unfold cP
  rw [Nat.add_sub_add_right]
  field_simp
  ring

/-- The `e₀` recursion at `k = 0`: `c⁺_{r+1}(a, j, 0) = A^{n-2j} c⁺_r(a, j, 0)`. -/
theorem cP_e0_zero (r n a j : ℕ) : cP A (r + 1) n a j 0 = A ^ n / A ^ (2 * j) * cP A r n a j 0 := by
  unfold cP
  simp only [gb_zero_right, qfac, Finset.range_zero, Finset.prod_empty]
  field_simp
  ring

/-- The `e₀` recursion at `k + 1`, for `a ≤ r`:
`A^{2a} c⁺_{r+1}(a, j, k+1) = A^{2(a+k+1)} A^{n-2j} c⁺_r(a, j, k+1) + corr_j c⁺_r(a, j+1, k)`, with the correction
`corr_j = A^{2j-n} (A^{2(j+1)} - A^{-2(j+1)})` of `sOver_pos_one`.  Pascal's rule on `G(r+1-a, k+1)`. -/
theorem cP_e0_succ {r a : ℕ} (har : a ≤ r) (n j k : ℕ) :
    cP A (r + 1) n a j (k + 1) * A ^ (2 * a) =
      A ^ (2 * (a + k + 1)) * (A ^ n / A ^ (2 * j)) * cP A r n a j (k + 1) +
      A ^ (2 * j) * (A ^ (2 * (j + 1)) - (A ^ (2 * (j + 1)))⁻¹) / A ^ n * cP A r n a (j + 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le har
  have hr := gb_ratio (A ^ 4) (j + k + 1) k
  rw [show j + k + 1 - k = j + 1 by omega] at hr
  have key : ∀ g : K, qfac (A ^ 4) (k + 1) * g * gb (A ^ 4) (j + k + 1) (k + 1) =
      qfac (A ^ 4) k * g * (((A ^ 4) ^ (j + 1) - 1) * gb (A ^ 4) (j + k + 1) k) := fun g => by
    rw [qfac_succ, ← hr]; ring
  unfold cP
  rw [show a + m + 1 - a = m + 1 by omega, show a + m - a = m by omega, gb_succ_succ,
    show j + (k + 1) = j + k + 1 by omega, show j + 1 + k = j + k + 1 by omega, key, key]
  field_simp
  ring

/-- The `e₀` recursion of the negative coefficient: `A^{2(i+k)} c⁻_{r+1} = A^{2i} A^{2(b+k)-n} c⁻_r`. -/
theorem cN_e0 (r n i b k : ℕ) :
    cN A (r + 1) n i b k * A ^ (2 * (i + k)) = A ^ (2 * i) * (A ^ (2 * (b + k)) / A ^ n) * cN A r n i b k := by
  unfold cN
  field_simp
  ring

/-- The `e₁` recursion at `k = 0`: `c⁻_{r+1}(i+1, b, 0) = A^{n-2b} c⁻_r(i, b, 0)`. -/
theorem cN_e1_zero (r n i b : ℕ) : cN A (r + 1) n (i + 1) b 0 = A ^ n / A ^ (2 * b) * cN A r n i b 0 := by
  unfold cN
  simp only [gb_zero_right, qfac, Finset.range_zero, Finset.prod_empty]
  field_simp
  ring

/-- The `e₁` recursion at `k + 1`, for `b ≤ n`: `c⁻_{r+1}(i+1, b, k+1)` is
`-A^{2(i+1)} D_{b+k+1} c⁻_r(i+1, b, k) + A^{n-2(b+k+1)} c⁻_r(i, b, k+1)`, with the correction
`D_j = A^{-n} (A^{4(n+1-j)} - 1)` of `sOver_neg_zero`.  The dual Pascal rule on `G(i+k+2, k+1)`. -/
theorem cN_e1_succ {n b : ℕ} (hb : b ≤ n) (r i k : ℕ) :
    cN A (r + 1) n (i + 1) b (k + 1) =
      -(A ^ (2 * (i + 1)) * ((A ^ (4 * (n + 1)) / A ^ (4 * (b + k + 1)) - 1) / A ^ n)) * cN A r n (i + 1) b k +
      A ^ n / A ^ (2 * (b + k + 1)) * cN A r n i b (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
  unfold cN
  rw [show b + m - b = m by omega, show i + 1 + (k + 1) = i + k + 1 + 1 by omega, gb_succ_succ', show i + k + 1 - k = i + 1 by omega,
    show i + 1 + k = i + k + 1 by omega, show i + (k + 1) = i + k + 1 by omega]
  by_cases hkm : k ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have hr := gb_ratio (A ^ 4) (k + d) k
    rw [show k + d - k = d by omega] at hr
    have key : ∀ g : K, qfac (A ^ 4) (k + 1) * g * gb (A ^ 4) (k + d) (k + 1) =
        qfac (A ^ 4) k * g * (((A ^ 4) ^ d - 1) * gb (A ^ 4) (k + d) k) := fun g => by
      rw [qfac_succ, ← hr]; ring
    rw [key, key]
    field_simp
    ring
  · rw [gb_eq_zero_of_lt (A ^ 4) (show m < k by omega), gb_eq_zero_of_lt (A ^ 4) (show m < k + 1 by omega)]
    ring

/-- The `e₁` recursion at `i = 0`, for `b ≤ n`: `c⁻_{r+1}(0, b, k+1) = -D_{b+k+1} c⁻_r(0, b, k)`. -/
theorem cN_e1_succ_zero {n b : ℕ} (hb : b ≤ n) (r k : ℕ) :
    cN A (r + 1) n 0 b (k + 1) = -((A ^ (4 * (n + 1)) / A ^ (4 * (b + k + 1)) - 1) / A ^ n) * cN A r n 0 b k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
  unfold cN
  rw [show b + m - b = m by omega, zero_add, zero_add, gb_self, gb_self]
  by_cases hkm : k ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have hr := gb_ratio (A ^ 4) (k + d) k
    rw [show k + d - k = d by omega] at hr
    rw [qfac_succ]
    have e : qfac (A ^ 4) k * ((A ^ 4) ^ (k + 1) - 1) * 1 * gb (A ^ 4) (k + d) (k + 1) =
        qfac (A ^ 4) k * (((A ^ 4) ^ d - 1) * gb (A ^ 4) (k + d) k) := by rw [← hr]; ring
    rw [e]
    field_simp
    ring
  · rw [gb_eq_zero_of_lt (A ^ 4) (show m < k by omega), gb_eq_zero_of_lt (A ^ 4) (show m < k + 1 by omega)]
    ring

end Scalars

/-! ### Two blocks side by side -/

section Place2
variable {K : Type*} [Field K] {N : ℕ}

/-- Two blocks side by side: `v` on the window `k, …, k + a - 1` and `w` on the window `k + a, …, k + a + b - 1` of
`N` strands, times a function `φ` of the other strands, `F ↦ φ F · v (bits of the first window) · w (bits of the
second window)`.  When `φ` depends only on the other strands (`OffWin k (a + b) φ`) it is `x ⊗ v ⊗ w ⊗ z` for
`φ = x ⊗ z`. -/
def place2 (k : ℕ) {a b : ℕ} (h : k + a + b ≤ N) (φ : (Fin N → Fin 2) → K) (v : V K a) (w : V K b) : V K N :=
  fun F => φ F * (v (win k (show k + a ≤ N by omega) F) * w (win (k + a) h F))

/-- The indicator of the bit `s` on strand `q`. -/
def bitAt (q : ℕ) (hq : q < N) (s : Fin 2) : (Fin N → Fin 2) → K := fun F => if F ⟨q, hq⟩ = s then 1 else 0

section Lin
variable (k : ℕ) {a b : ℕ} (h : k + a + b ≤ N) (φ : (Fin N → Fin 2) → K)

/-- `place2` is linear in each block. -/
theorem place2_add_left (v v' : V K a) (w : V K b) :
    place2 k h φ (v + v') w = place2 k h φ v w + place2 k h φ v' w := by
  funext F; simp only [place2, Pi.add_apply]; ring

theorem place2_smul_left (c : K) (v : V K a) (w : V K b) :
    place2 k h φ (c • v) w = c • place2 k h φ v w := by
  funext F; simp only [place2, Pi.smul_apply, smul_eq_mul]; ring

theorem place2_zero_left (w : V K b) : place2 k h φ (0 : V K a) w = 0 := by
  funext F; simp [place2]

theorem place2_add_right (v : V K a) (w w' : V K b) :
    place2 k h φ v (w + w') = place2 k h φ v w + place2 k h φ v w' := by
  funext F; simp only [place2, Pi.add_apply]; ring

theorem place2_sub_right (v : V K a) (w w' : V K b) :
    place2 k h φ v (w - w') = place2 k h φ v w - place2 k h φ v w' := by
  funext F; simp only [place2, Pi.sub_apply]; ring

theorem place2_smul_right (c : K) (v : V K a) (w : V K b) :
    place2 k h φ v (c • w) = c • place2 k h φ v w := by
  funext F; simp only [place2, Pi.smul_apply, smul_eq_mul]; ring

theorem place2_zero_right (v : V K a) : place2 k h φ v (0 : V K b) = 0 := by
  funext F; simp [place2]

/-- The second block as the window factor of `place`. -/
theorem place2_eq_place (v : V K a) (w : V K b) :
    place2 k h φ v w = place (k + a) h (fun F => φ F * v (win k (show k + a ≤ N by omega) F)) w := by
  funext F; simp only [place2, place]; ring

end Lin

variable (k : ℕ) {a : ℕ} (φ : (Fin N → Fin 2) → K)

omit [Field K] in
/-- The bits of a window, and of its first and last `m` strands. -/
theorem win_apply {p m : ℕ} (hp : p + m ≤ N) (F : Fin N → Fin 2) (x : Fin m) :
    win p hp F x = F ⟨p + x, by omega⟩ := rfl

omit [Field K] in
theorem init_win {p m : ℕ} (hp : p + (m + 1) ≤ N) (hp' : p + m ≤ N) (F : Fin N → Fin 2) :
    Fin.init (win p hp F) = win p hp' F := rfl

omit [Field K] in
theorem tail_win {p m : ℕ} (hp : p + (m + 1) ≤ N) (hp' : p + 1 + m ≤ N) (F : Fin N → Fin 2) :
    Fin.tail (win p hp F) = win (p + 1) hp' F := by
  funext x; simp only [Fin.tail, win, winIdx]; congr 1; ext; simp; omega

/-- `(v ⊗ e_s) ⊗ w = v ⊗ (e_s ⊗ w)`. -/
theorem place2_tens_left {r n : ℕ} (h : k + (r + 1) + n ≤ N) (h' : k + r + (n + 1) ≤ N) (v : V K r) (s : Fin 2)
    (w : V K n) : place2 k h φ (tens v s) w = place2 k h' φ v (pre s w) := by
  funext F
  simp only [place2, tens, pre, init_win _ (show k + r ≤ N by omega), tail_win _ (show k + r + 1 + n ≤ N by omega)]
  have e1 : win k (show k + (r + 1) ≤ N by omega) F (Fin.last r) = F ⟨k + r, by omega⟩ := rfl
  have e2 : win (k + r) h' F 0 = F ⟨k + r, by omega⟩ := rfl
  rw [e1, e2]
  split_ifs <;> first | rfl | simp

/-- `v ⊗ (w ⊗ e_s) = (v ⊗ w) · [bit s on the strand after w]`. -/
theorem place2_tens_right {n : ℕ} (q : ℕ) (hq : q < N) (hqe : q = k + a + n) (h : k + a + (n + 1) ≤ N)
    (h' : k + a + n ≤ N) (v : V K a) (s : Fin 2) (w : V K n) :
    place2 k h φ v (tens w s) = place2 k h' (fun F => φ F * bitAt q hq s F) v w := by
  subst hqe
  funext F
  simp only [place2, tens, bitAt, init_win _ h']
  have e1 : win (k + a) h F (Fin.last n) = F ⟨k + a + n, hq⟩ := rfl
  rw [e1]
  split_ifs <;> simp

/-- A bit on a strand off the window keeps a function off the window. -/
theorem offWin_mul_bitAt {p m : ℕ} {ψ : (Fin N → Fin 2) → K} (hψ : OffWin p m ψ) (q : ℕ) (hq : q < N)
    (hqm : q < p ∨ p + m ≤ q) (s : Fin 2) : OffWin p m (fun F => ψ F * bitAt q hq s F) := by
  intro F G hFG
  simp only [bitAt]
  rw [hψ F G hFG, hFG ⟨q, hq⟩ (by simp only; omega)]

/-- The first block, as part of the function off the window of the second block (with one more strand). -/
theorem offWin_place2_first {r n : ℕ} (h' : k + r + (n + 1) ≤ N) {ψ : (Fin N → Fin 2) → K}
    (hψ : OffWin k (r + (n + 1)) ψ) (v : V K r) :
    OffWin (k + r) (n + 1) (fun F => ψ F * v (win k (show k + r ≤ N by omega) F)) := by
  intro F G hFG
  have h1 : Agree k (r + (n + 1)) F G := fun t ht => hFG t (by omega)
  have h2 : win k (show k + r ≤ N by omega) F = win k (show k + r ≤ N by omega) G := by
    funext x; exact hFG _ (by simp only [winIdx]; omega)
  simp only; rw [hψ F G h1, h2]

end Place2

/-! ### The cabled crossing on `u_i ⊗ u_j` -/

section Cross
open JonesRec.TLC Finset.HasAntidiagonal
variable {K : Type*} [Field K] {A : K} (hA : A ≠ 0) {N : ℕ}
include hA

/-- **Formula (E), positive crossing.**  On the strands `k, …, k + r + n - 1` of `N`, the `r`-block crossing over
the `n`-block sends `u_i ⊗ u_j` to `Σ_{k + a = i} c⁺ u_{j+k} ⊗ u_a` (`cP`), for any function `φ` of the other strands,
every `i, j` and every `A ≠ 0`. -/
theorem Xab_place2_pos (k n : ℕ) : ∀ (r : ℕ) (h : k + r + n ≤ N) (h' : k + n + r ≤ N)
    (φ : (Fin N → Fin 2) → K), OffWin k (r + n) φ → ∀ i j : ℕ,
    ((tensorCat A hA).Xab A N k r n).1 *ᵥ place2 k h φ (u A r i) (u A n j) =
      ∑ p ∈ antidiagonal i, cP A r n p.2 j p.1 • place2 k h' φ (u A n (j + p.1)) (u A r p.2)
  | 0, h, h', φ, hφ, i, j => by
    show (1 : M K N N) *ᵥ _ = _
    rw [one_mulVec]
    rcases i with _ | i
    · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      funext F
      simp [place2, cP, u, qfac]
    · have hz : u A 0 (i + 1) = 0 := by funext g; simp [u]
      rw [hz, place2_zero_left]
      refine (Finset.sum_eq_zero fun p hp => ?_).symm
      rcases p with ⟨c, a⟩
      rcases a with _ | a
      · have hc : c = i + 1 := by simpa using hp
        subst hc
        simp [cP]
      · have : u A 0 (a + 1) = 0 := by funext g; simp [u]
        rw [this, place2_zero_right, smul_zero]
  | r + 1, h, h', φ, hφ, i, j => by
    have hq : k + r + n < N := by omega
    have h1 : k + r + (n + 1) ≤ N := by omega
    have hr : k + r + n ≤ N := by omega
    have hr' : k + n + r ≤ N := by omega
    have hφs : ∀ s, OffWin k (r + n) (fun F => φ F * bitAt (k + r + n) hq s F) := fun s =>
      offWin_mul_bitAt (fun F G hFG => hφ F G fun t ht => hFG t (by omega)) _ hq (Or.inr (by omega)) s
    have hφ1 : OffWin k (r + (n + 1)) φ := fun F G hFG => hφ F G fun t ht => hFG t (by omega)
    have hS0 : ∀ i', ((tensorCat A hA).sOver A N (k + r) n).1 *ᵥ place2 k h φ (tens (u A r i') 0) (u A n j) =
        (A ^ n / A ^ (2 * j)) • place2 k hr (fun F => φ F * bitAt (k + r + n) hq 0 F) (u A r i') (u A n j) := by
      intro i'
      rw [place2_tens_left k φ h h1, place2_eq_place k h1 φ (u A r i'),
        sOver_pos_zero_at A hA (k + r) n h1 (offWin_place2_first k h1 hφ1 _) j,
        ← place2_eq_place k h1 φ (u A r i'), place2_tens_right k φ (k + r + n) hq rfl h1 hr]
    have hS1 : ∀ i', ((tensorCat A hA).sOver A N (k + r) n).1 *ᵥ place2 k h φ (tens (u A r i') 1) (u A n j) =
        (A ^ (2 * j) / A ^ n) • place2 k hr (fun F => φ F * bitAt (k + r + n) hq 1 F) (u A r i') (u A n j) +
        (A ^ (2 * j) * (A ^ (2 * (j + 1)) - (A ^ (2 * (j + 1)))⁻¹) / A ^ n) •
          place2 k hr (fun F => φ F * bitAt (k + r + n) hq 0 F) (u A r i') (u A n (j + 1)) := by
      intro i'
      rw [place2_tens_left k φ h h1, place2_eq_place k h1 φ (u A r i'),
        sOver_pos_one_at A hA (k + r) n h1 (offWin_place2_first k h1 hφ1 _) j,
        ← place2_eq_place k h1 φ (u A r i'), ← place2_eq_place k h1 φ (u A r i'),
        place2_tens_right k φ (k + r + n) hq rfl h1 hr, place2_tens_right k φ (k + r + n) hq rfl h1 hr]
    have hout : ∀ s J I, place2 k h' φ (u A n J) (tens (u A r I) s) =
        place2 k hr' (fun F => φ F * bitAt (k + r + n) hq s F) (u A n J) (u A r I) := fun s J I =>
      place2_tens_right k φ (k + r + n) hq (by omega) h' hr' _ s _
    have IH := fun s => Xab_place2_pos k n r hr hr' _ (hφs s)
    have hsplit : ∀ x : V K N, ((tensorCat A hA).Xab A N k (r + 1) n).1 *ᵥ x =
        ((tensorCat A hA).Xab A N k r n).1 *ᵥ (((tensorCat A hA).sOver A N (k + r) n).1 *ᵥ x) := fun x => by
      rw [mulVec_mulVec]; rfl
    rw [hsplit]
    rcases i with _ | i
    · rw [u_succ, if_pos rfl, add_zero, place2_smul_left, mulVec_smul, hS0, mulVec_smul, mulVec_smul, IH,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.sum_singleton]
      dsimp only
      rw [u_succ, if_pos rfl, place2_add_right, place2_zero_right, place2_smul_right, hout]
      simp only [add_zero, smul_smul, cP_e0_zero hA]
      congr 1
      ring
    · rw [u_succ, if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel, place2_add_left, place2_smul_left]
      simp only [mulVec_add, mulVec_smul, hS0, hS1, IH]
      have hR : ∀ p : ℕ × ℕ, cP A (r + 1) n p.2 j p.1 • place2 k h' φ (u A n (j + p.1)) (u A (r + 1) p.2) =
          (cP A (r + 1) n p.2 j p.1 * A ^ (2 * p.2)) •
            place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 0 F) (u A n (j + p.1)) (u A r p.2) +
          (if p.2 = 0 then 0 else cP A (r + 1) n p.2 j p.1 •
            place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 1 F) (u A n (j + p.1)) (u A r (p.2 - 1))) := by
        intro p
        rw [u_succ, place2_add_right, place2_smul_right, hout, smul_add, smul_smul]
        split_ifs
        · rw [place2_zero_right, smul_zero]
        · rw [hout]
      have e1 : ∑ p ∈ antidiagonal (i + 1), (if p.2 = 0 then 0 else cP A (r + 1) n p.2 j p.1 •
            place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 1 F) (u A n (j + p.1)) (u A r (p.2 - 1))) =
          (A ^ (2 * j) / A ^ n) • ∑ p ∈ antidiagonal i,
            cP A r n p.2 j p.1 • place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 1 F) (u A n (j + p.1)) (u A r p.2) := by
        rw [Finset.Nat.sum_antidiagonal_succ', if_pos rfl, zero_add, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, cP_e1 hA, smul_smul]
      have e0 : ∑ p ∈ antidiagonal (i + 1), (cP A (r + 1) n p.2 j p.1 * A ^ (2 * p.2)) •
            place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 0 F) (u A n (j + p.1)) (u A r p.2) =
          A ^ (2 * (i + 1)) • (A ^ n / A ^ (2 * j)) • ∑ p ∈ antidiagonal (i + 1),
            cP A r n p.2 j p.1 • place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 0 F) (u A n (j + p.1)) (u A r p.2) +
          (A ^ (2 * j) * (A ^ (2 * (j + 1)) - (A ^ (2 * (j + 1)))⁻¹) / A ^ n) • ∑ p ∈ antidiagonal i,
            cP A r n p.2 (j + 1) p.1 •
              place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 0 F) (u A n (j + 1 + p.1)) (u A r p.2) := by
        rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, smul_add, smul_add,
          Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, add_assoc (G := V K N), ← Finset.sum_add_distrib]
        congr 1
        · dsimp only
          rw [smul_smul, smul_smul, cP_e0_zero hA]
          congr 1
          ring
        · refine Finset.sum_congr rfl fun p hp => ?_
          have hpi : p.1 + p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          dsimp only
          by_cases har : p.2 ≤ r
          · rw [show j + 1 + p.1 = j + (p.1 + 1) by ring, smul_smul, smul_smul, smul_smul, ← add_smul,
              cP_e0_succ hA har, show p.2 + p.1 + 1 = i + 1 by omega]
          · rw [u_eq_zero_of_lt A (show r < p.2 by omega), place2_zero_right, place2_zero_right]
            simp
      rw [Finset.sum_congr rfl fun p _ => hR p, Finset.sum_add_distrib, e0, e1]
      abel

/-- **Formula (E), negative crossing.**  The same block crossing at `A⁻¹` sends `u_i ⊗ u_j` to
`Σ_{k + b = j} c⁻ u_b ⊗ u_{i+k}` (`cN`). -/
theorem Xab_place2_neg (k n : ℕ) : ∀ (r : ℕ) (h : k + r + n ≤ N) (h' : k + n + r ≤ N)
    (φ : (Fin N → Fin 2) → K), OffWin k (r + n) φ → ∀ i j : ℕ,
    ((tensorCat A hA).Xab A⁻¹ N k r n).1 *ᵥ place2 k h φ (u A r i) (u A n j) =
      ∑ p ∈ antidiagonal j, cN A r n i p.2 p.1 • place2 k h' φ (u A n p.2) (u A r (i + p.1))
  | 0, h, h', φ, hφ, i, j => by
    show (1 : M K N N) *ᵥ _ = _
    rw [one_mulVec]
    have hz : ∀ m, m ≠ 0 → u A 0 m = 0 := fun m hm => by funext g; simp [u, hm]
    rcases i with _ | i
    · rw [Finset.sum_eq_single_of_mem (0, j) (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp))
        fun p hp hne => ?_]
      · funext F
        simp [place2, cN, u, qfac]
      · have hp1 : p.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by
          have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; simp only at this ⊢; omega))
        rw [zero_add, hz _ hp1, place2_zero_right, smul_zero]
    · rw [hz _ (Nat.succ_ne_zero i), place2_zero_left]
      refine (Finset.sum_eq_zero fun p _ => ?_).symm
      rw [hz _ (by omega), place2_zero_right, smul_zero]
  | r + 1, h, h', φ, hφ, i, j => by
    have hq : k + r + n < N := by omega
    have h1 : k + r + (n + 1) ≤ N := by omega
    have hr : k + r + n ≤ N := by omega
    have hr' : k + n + r ≤ N := by omega
    have hφs : ∀ s, OffWin k (r + n) (fun F => φ F * bitAt (k + r + n) hq s F) := fun s =>
      offWin_mul_bitAt (fun F G hFG => hφ F G fun t ht => hFG t (by omega)) _ hq (Or.inr (by omega)) s
    have hφ1 : OffWin k (r + (n + 1)) φ := fun F G hFG => hφ F G fun t ht => hFG t (by omega)
    have hS0 : ∀ i' j', ((tensorCat A hA).sOver A⁻¹ N (k + r) n).1 *ᵥ
        place2 k h φ (tens (u A r i') 0) (u A n j') =
        (A ^ (2 * j') / A ^ n) • place2 k hr (fun F => φ F * bitAt (k + r + n) hq 0 F) (u A r i') (u A n j') -
        (if j' = 0 then 0 else ((A ^ (4 * (n + 1)) / A ^ (4 * j') - 1) / A ^ n) •
          place2 k hr (fun F => φ F * bitAt (k + r + n) hq 1 F) (u A r i') (u A n (j' - 1))) := by
      intro i' j'
      rw [place2_tens_left k φ h h1, place2_eq_place k h1 φ (u A r i'),
        sOver_neg_zero_at A hA (k + r) n h1 (offWin_place2_first k h1 hφ1 _) j',
        ← place2_eq_place k h1 φ (u A r i'), place2_tens_right k φ (k + r + n) hq rfl h1 hr]
      rcases j' with _ | j'
      · rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _), ← place2_eq_place k h1 φ (u A r i'),
          place2_tens_right k φ (k + r + n) hq rfl h1 hr]
    have hS1 : ∀ i' j', ((tensorCat A hA).sOver A⁻¹ N (k + r) n).1 *ᵥ
        place2 k h φ (tens (u A r i') 1) (u A n j') =
        (A ^ n / A ^ (2 * j')) • place2 k hr (fun F => φ F * bitAt (k + r + n) hq 1 F) (u A r i') (u A n j') := by
      intro i' j'
      rw [place2_tens_left k φ h h1, place2_eq_place k h1 φ (u A r i'),
        sOver_neg_one_at A hA (k + r) n h1 (offWin_place2_first k h1 hφ1 _) j',
        ← place2_eq_place k h1 φ (u A r i'), place2_tens_right k φ (k + r + n) hq rfl h1 hr]
    have hout : ∀ s J I, place2 k h' φ (u A n J) (tens (u A r I) s) =
        place2 k hr' (fun F => φ F * bitAt (k + r + n) hq s F) (u A n J) (u A r I) := fun s J I =>
      place2_tens_right k φ (k + r + n) hq (by omega) h' hr' _ s _
    have IH := fun s => Xab_place2_neg k n r hr hr' _ (hφs s)
    have hsplit : ∀ x : V K N, ((tensorCat A hA).Xab A⁻¹ N k (r + 1) n).1 *ᵥ x =
        ((tensorCat A hA).Xab A⁻¹ N k r n).1 *ᵥ (((tensorCat A hA).sOver A⁻¹ N (k + r) n).1 *ᵥ x) := fun x => by
      rw [mulVec_mulVec]; rfl
    have hR : ∀ p : ℕ × ℕ, cN A (r + 1) n i p.2 p.1 • place2 k h' φ (u A n p.2) (u A (r + 1) (i + p.1)) =
        (cN A (r + 1) n i p.2 p.1 * A ^ (2 * (i + p.1))) •
          place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 0 F) (u A n p.2) (u A r (i + p.1)) +
        (if i + p.1 = 0 then 0 else cN A (r + 1) n i p.2 p.1 •
          place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 1 F) (u A n p.2) (u A r (i + p.1 - 1))) := by
      intro p
      rw [u_succ, place2_add_right, place2_smul_right, hout, smul_add, smul_smul]
      split_ifs
      · rw [place2_zero_right, smul_zero]
      · rw [hout]
    have e0 : ∀ i', ∑ p ∈ antidiagonal j, (cN A (r + 1) n i' p.2 p.1 * A ^ (2 * (i' + p.1))) •
          place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 0 F) (u A n p.2) (u A r (i' + p.1)) =
        A ^ (2 * i') • (A ^ (2 * j) / A ^ n) • ∑ p ∈ antidiagonal j, cN A r n i' p.2 p.1 •
          place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 0 F) (u A n p.2) (u A r (i' + p.1)) := by
      intro i'
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpj : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [smul_smul, smul_smul, cN_e0 hA, show p.2 + p.1 = j by omega]
    rw [hsplit, Finset.sum_congr rfl fun p _ => hR p, Finset.sum_add_distrib, e0]
    rcases i with _ | i <;> rcases j with _ | j
    · rw [u_succ, if_pos rfl, add_zero, place2_smul_left, mulVec_smul, hS0, if_pos rfl, sub_zero, mulVec_smul,
        mulVec_smul, IH, Finset.Nat.antidiagonal_zero]
      simp only [Finset.sum_singleton]
      rw [if_pos trivial]
      exact (add_zero _).symm
    · rw [u_succ, if_pos rfl, add_zero, place2_smul_left, mulVec_smul, hS0, if_neg (Nat.succ_ne_zero _),
        Nat.add_sub_cancel, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_smul, IH, IH]
      have eq1 : ∑ x ∈ antidiagonal (j + 1), (if 0 + x.1 = 0 then 0 else cN A (r + 1) n 0 x.2 x.1 •
            place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 1 F) (u A n x.2) (u A r (0 + x.1 - 1))) =
          -(A ^ (2 * 0) • ((A ^ (4 * (n + 1)) / A ^ (4 * (j + 1)) - 1) / A ^ n) • ∑ p ∈ antidiagonal j,
            cN A r n 0 p.2 p.1 • place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 1 F) (u A n p.2)
              (u A r (0 + p.1))) := by
        have e00 : (0 : ℕ) + (0, j + 1).1 = 0 := rfl
        rw [Finset.Nat.sum_antidiagonal_succ, if_pos e00, zero_add, Finset.smul_sum, Finset.smul_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpj : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        dsimp only
        rw [if_neg (by omega), show 0 + (p.1 + 1) - 1 = 0 + p.1 by omega]
        by_cases hbn : p.2 ≤ n
        · rw [cN_e1_succ_zero hA hbn, smul_smul, smul_smul, ← neg_smul, show p.2 + p.1 + 1 = j + 1 by omega]
          congr 1
          ring
        · rw [u_eq_zero_of_lt A (show n < p.2 by omega), place2_zero_left]
          simp
      rw [eq1, smul_sub]
      abel
    · rw [u_succ, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, place2_add_left, place2_smul_left, mulVec_add,
        mulVec_smul, hS0, hS1, if_pos rfl, sub_zero, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, IH, IH,
        Finset.Nat.antidiagonal_zero]
      simp only [Finset.sum_singleton]
      rw [if_neg (by omega), show i + 1 + 0 - 1 = i + 0 by omega, cN_e1_zero hA]
      simp only [smul_smul]
    · rw [u_succ, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, place2_add_left, place2_smul_left, mulVec_add,
        mulVec_smul, hS0, hS1, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, mulVec_add, mulVec_smul,
        mulVec_sub, mulVec_smul, mulVec_smul, mulVec_smul, IH, IH, IH]
      have eq1 : ∑ x ∈ antidiagonal (j + 1), (if i + 1 + x.1 = 0 then 0 else cN A (r + 1) n (i + 1) x.2 x.1 •
            place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 1 F) (u A n x.2) (u A r (i + 1 + x.1 - 1))) =
          -(A ^ (2 * (i + 1)) • ((A ^ (4 * (n + 1)) / A ^ (4 * (j + 1)) - 1) / A ^ n) • ∑ p ∈ antidiagonal j,
            cN A r n (i + 1) p.2 p.1 • place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 1 F) (u A n p.2)
              (u A r (i + 1 + p.1))) +
          (A ^ n / A ^ (2 * (j + 1))) • ∑ p ∈ antidiagonal (j + 1),
            cN A r n i p.2 p.1 • place2 k hr' (fun F => φ F * bitAt (k + r + n) hq 1 F) (u A n p.2)
              (u A r (i + p.1)) := by
        rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, smul_add, Finset.smul_sum,
          Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib, add_left_comm (G := V K N),
          ← Finset.sum_add_distrib]
        congr 1
        · dsimp only
          rw [if_neg (by omega), show i + 1 + 0 - 1 = i + 0 by omega, cN_e1_zero hA, smul_smul]
        · refine Finset.sum_congr rfl fun p hp => ?_
          have hpj : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          dsimp only
          rw [if_neg (by omega), show i + 1 + (p.1 + 1) - 1 = i + 1 + p.1 by omega,
            show i + (p.1 + 1) = i + 1 + p.1 by omega]
          by_cases hbn : p.2 ≤ n
          · rw [cN_e1_succ hA hbn, smul_smul, smul_smul, smul_smul, ← neg_smul, ← add_smul,
              show p.2 + p.1 + 1 = j + 1 by omega]
            congr 1
            ring
          · rw [u_eq_zero_of_lt A (show n < p.2 by omega), place2_zero_left]
            simp
      rw [eq1, smul_sub]
      abel

/-- **(E), positive, equal colours, as the crossing bound reads it**: for `i, j ≤ n` the sum runs over the `k` with
`k ≤ i` and `j + k ≤ n` (the other terms vanish, `u_{j+k} = 0`). -/
theorem Xab_place2_pos_range (k n : ℕ) (h : k + n + n ≤ N) (φ : (Fin N → Fin 2) → K) (hφ : OffWin k (n + n) φ)
    {i j : ℕ} (hj : j ≤ n) :
    ((tensorCat A hA).Xab A N k n n).1 *ᵥ place2 k h φ (u A n i) (u A n j) =
      ∑ m ∈ Finset.range (min i (n - j) + 1), cP A n n (i - m) j m • place2 k h φ (u A n (j + m)) (u A n (i - m)) := by
  rw [Xab_place2_pos hA k n n h h φ hφ i j, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun m hm hm' => ?_).symm
  have h1 := Finset.mem_range.1 hm
  have h2 : ¬ m < min i (n - j) + 1 := fun h => hm' (Finset.mem_range.2 h)
  dsimp only
  rw [u_eq_zero_of_lt A (show n < j + m by omega), place2_zero_left, smul_zero]

/-- **(E), negative, equal colours, as the crossing bound reads it**: for `i, j ≤ n` the sum runs over the `k` with
`k ≤ j` and `i + k ≤ n`. -/
theorem Xab_place2_neg_range (k n : ℕ) (h : k + n + n ≤ N) (φ : (Fin N → Fin 2) → K) (hφ : OffWin k (n + n) φ)
    {i j : ℕ} (hi : i ≤ n) :
    ((tensorCat A hA).Xab A⁻¹ N k n n).1 *ᵥ place2 k h φ (u A n i) (u A n j) =
      ∑ m ∈ Finset.range (min (n - i) j + 1), cN A n n i (j - m) m • place2 k h φ (u A n (j - m)) (u A n (i + m)) := by
  rw [Xab_place2_neg hA k n n h h φ hφ i j, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun m hm hm' => ?_).symm
  have h1 := Finset.mem_range.1 hm
  have h2 : ¬ m < min (n - i) j + 1 := fun h => hm' (Finset.mem_range.2 h)
  dsimp only
  rw [u_eq_zero_of_lt A (show n < i + m by omega), place2_zero_right, smul_zero]

end Cross

/-! ### The moduli, and the unconditional crossing bounds -/

section Bound
variable {A : ℂ} (hA1 : ‖A‖ = 1)
include hA1

/-- `|A⁴| = 1`. -/
theorem norm_A4 : ‖A ^ 4‖ = 1 := by rw [norm_pow, hA1, one_pow]

/-- **The modulus of a positive coefficient** at `|A| = 1`: `|Π_{s≤k} (t^s - 1)| |G(r-a, k)| |G(j+k, k)|`. -/
theorem norm_cP (r n a j k : ℕ) :
    ‖cP A r n a j k‖ = ‖qfac (A ^ 4) k‖ * ‖gb (A ^ 4) (r - a) k‖ * ‖gb (A ^ 4) (j + k) k‖ := by
  unfold cP
  rw [norm_mul, norm_div, norm_pow, norm_pow, hA1, one_pow, one_pow, div_one, one_mul, norm_mul, norm_mul]

/-- **The modulus of a negative coefficient** at `|A| = 1`: `|Π_{s≤k} (t^s - 1)| |G(i+k, k)| |G(n-b, k)|`. -/
theorem norm_cN (r n i b k : ℕ) :
    ‖cN A r n i b k‖ = ‖qfac (A ^ 4) k‖ * ‖gb (A ^ 4) (i + k) k‖ * ‖gb (A ^ 4) (n - b) k‖ := by
  unfold cN
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, norm_pow, norm_pow, hA1,
    one_pow, one_pow, div_one, one_mul, norm_mul, norm_mul]

/-- **The oriented crossing bound, positive crossing, unconditional**: the coefficients of (E)
(`Xab_place2_pos_range`) satisfy the hypothesis of `cross_bound_pos`, so for every pair of orientations
`Σ_k |c_k| γ_{o₁}(i-k) γ_{o₂}(j+k) ≤ 3^n γ_{o₁}(i) γ_{o₂}(j)`, with `t = A⁴`. -/
theorem cross_bound_pos_E (o1 o2 : Bool) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ∑ m ∈ Finset.range (min i (n - j) + 1),
        ‖cP A n n (i - m) j m‖ * (gw (A ^ 4) n o1 (i - m) * gw (A ^ 4) n o2 (j + m)) ≤
      3 ^ n * (gw (A ^ 4) n o1 i * gw (A ^ 4) n o2 j) :=
  cross_bound_pos (norm_A4 hA1) o1 o2 hi hj (fun m => cP A n n (i - m) j m) fun m hm _ => by
    rw [norm_cP hA1, show n - (i - m) = n - i + m by omega]

/-- **The oriented crossing bound, negative crossing, unconditional**: the coefficients of (E)
(`Xab_place2_neg_range`) satisfy the hypothesis of `cross_bound_neg`. -/
theorem cross_bound_neg_E (o1 o2 : Bool) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ∑ m ∈ Finset.range (min (n - i) j + 1),
        ‖cN A n n i (j - m) m‖ * (gw (A ^ 4) n o1 (i + m) * gw (A ^ 4) n o2 (j - m)) ≤
      3 ^ n * (gw (A ^ 4) n o1 i * gw (A ^ 4) n o2 j) :=
  cross_bound_neg (norm_A4 hA1) o1 o2 hi hj (fun m => cN A n n i (j - m) m) fun m _ hm => by
    rw [norm_cN hA1, show n - (j - m) = n - j + m by omega]

end Bound

end JonesRec.Recon.CoeffP

#print axioms JonesRec.Recon.CoeffP.Xab_place2_pos
#print axioms JonesRec.Recon.CoeffP.Xab_place2_neg
#print axioms JonesRec.Recon.CoeffP.Xab_place2_pos_range
#print axioms JonesRec.Recon.CoeffP.Xab_place2_neg_range
#print axioms JonesRec.Recon.CoeffP.norm_cP
#print axioms JonesRec.Recon.CoeffP.norm_cN
#print axioms JonesRec.Recon.CoeffP.cross_bound_pos_E
#print axioms JonesRec.Recon.CoeffP.cross_bound_neg_E
