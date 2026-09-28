import JonesRec.Engine.SixJPoly
import JonesRec.QSeries.VWP

/-! # The weights of the 6j table

The orthogonality of the table `{n n 2a; n j 2b}` in the row index is, once the prefactors `fA(a) gB(b)`
are separated off (`entry_eq`), an orthogonality of the Racah sums `S(a, b)` with respect to the weights
`W(b) = fA(b)² Δ_{2b} / (θ(n,n,2b) θ(n,j,2b))`. This file collects what is needed about them:

* `Wt_eq`: the closed form `W(b) = [n]!³ [j]! · Wexp(b)`, a quotient of q-factorials;
* `symW`: the symmetrisation `W(a) α(a) = W(a+1) γ(a+1)` of the three-term recurrence
  (`racah_rec`, `racah_rec0`) — under `D_W` the tridiagonal matrix `T` becomes symmetric;
* `racS_last`, `lastrow_term`: the last row `a = min n p` of the table is a single term, and
  `W(min) W(b) F(min, b, n+p)² = vwpT(b) / vwpR`, the summand of the very-well-poised `₆φ₅` sum;
* `gB_sq_normG`: the column prefactor squared, against the engine `g[e]`, is `c² W(b)` with
  `c = 1 / ([n]!³ [j]!)`.
-/

namespace JonesRec
namespace Table

open QSeries

variable {K : Type*} [Field K]

/-- The weight `W(b) = fA(b)² · Δ_{2b} / (θ(n,n,2b) θ(n,j,2b))`. -/
noncomputable def Wt (A : K) (n j p b : ℕ) : K :=
  fA A n p b ^ 2 * Engine.loop A (2 * b) / (Engine.theta A n n (2 * b) * Engine.theta A n j (2 * b))

/-- Its closed form, without the constant `[n]!³ [j]!`:
`(-1)^{n+p} [2b+1] [b]!² [p+b-n]! [n+b-p]! [p-b]! [n-b]! / ([p+b+1]! [n+b+1]!)`. -/
noncomputable def Wexp (v : K) (n p b : ℕ) : K :=
  (-1) ^ (n + p) * qn v (2 * b + 1) * qfac v b ^ 2 * qfac v (p + b - n) * qfac v (n + b - p) * qfac v (p - b)
    * qfac v (n - b) * rf v ((p : ℤ) + b + 1) * rf v ((n : ℤ) + b + 1)

/-- `Wt(b) = [n]!³ [j]! · Wexp(b)`. -/
theorem Wt_eq {A : K} {L : ℕ} (hg : Generic (A ^ 2) L) {n j p b : ℕ} (hp : n + j = 2 * p)
    (hb1 : n ≤ p + b) (hb2 : p ≤ n + b) (hb3 : b ≤ p) (hb4 : b ≤ n) (hL : 2 * (n + p) + 2 ≤ L) :
    Wt A n j p b = qfac (A ^ 2) n ^ 3 * qfac (A ^ 2) j * Wexp (A ^ 2) n p b := by
  unfold Wt fA hpref Wexp
  rw [theta_nn A hb4, theta_nj A hp hb1 hb2 hb3, engine_loop_eq]
  simp only [engine_qfact_eq_sq]
  have hne : ∀ m, m ≤ L → qfac (A ^ 2) m ≠ 0 := fun m hm => qfac_ne_zero hg m hm
  rw [rf_of_nonneg _ (by omega), rf_of_nonneg _ (by omega), show ((p : ℤ) + b + 1).toNat = p + b + 1 by omega,
    show ((n : ℤ) + b + 1).toNat = n + b + 1 by omega]
  have hsg : ((-1 : K) ^ (n + b) * (-1) ^ (p + b)) = (-1) ^ (n + p) := by
    rw [← pow_add, show n + b + (p + b) = (n + p) + 2 * b by ring, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hsg2 : ((-1 : K) ^ (2 * b)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  push_cast
  rw [hsg2, one_mul]
  have hev : ∀ k : ℕ, ((-1 : K)) ^ (k * 2) = 1 := fun k => by rw [mul_comm, pow_mul]; simp
  have hev4 : ∀ k : ℕ, ((-1 : K)) ^ (k * 4) = 1 := fun k => by rw [mul_comm, pow_mul]; norm_num
  field_simp [hne n (by omega), hne j (by omega), hne (2 * b) (by omega), hne (n + b + 1) (by omega),
    hne (p + b + 1) (by omega), hne (n - b) (by omega), hne (p - b) (by omega), hne b (by omega),
    hne (p + b - n) (by omega), hne (n + b - p) (by omega)]
  ring_nf
  simp only [hev, mul_one]

/-- **Symmetrisation**: `W(a) α(a) = W(a+1) γ(a+1)` for `amin ≤ a < min n p`. -/
theorem symW {A : K} {L : ℕ} (hA : A ≠ 0) (hg : Generic (A ^ 2) L) {n j p amin a : ℕ} (hp : n + j = 2 * p)
    (hamin : amin = n - p ∨ amin = p - n) (hlo1 : n ≤ p + amin) (hlo2 : p ≤ n + amin)
    (ha1 : amin ≤ a) (ha2 : a + 1 ≤ min n p) (hL : 5 * (n + p) + 8 ≤ L) :
    Wt A n j p a * alC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) a
      = Wt A n j p (a + 1) * gaC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) (a + 1) := by
  rw [Wt_eq hg hp (by omega) (by omega) (by omega) (by omega) (by omega),
    Wt_eq hg hp (by omega) (by omega) (by omega) (by omega) (by omega)]
  rw [mul_assoc (qfac (A ^ 2) n ^ 3 * qfac (A ^ 2) j), mul_assoc (qfac (A ^ 2) n ^ 3 * qfac (A ^ 2) j)]
  congr 1
  -- both weights over the common factors `[a]!² [p+a-n]! [n+a-p]! [p-a-1]! [n-a-1]! / ([p+a+2]! [n+a+2]!)`
  unfold Wexp
  set v : K := A ^ 2 with hv_def
  have hv : v ≠ 0 := pow_ne_zero _ hA
  have hd : v - v⁻¹ ≠ 0 := by
    have := hg 1 le_rfl (by omega); intro h0; apply this; simp [qn, h0]
  have e1 : qfac v (p + (a + 1) - n) = qfac v (p + a - n) * qn v (((p + a - n : ℕ) : ℤ) + 1) := by
    rw [show p + (a + 1) - n = (p + a - n) + 1 by omega, qfac_succ]
  have e2 : qfac v (n + (a + 1) - p) = qfac v (n + a - p) * qn v (((n + a - p : ℕ) : ℤ) + 1) := by
    rw [show n + (a + 1) - p = (n + a - p) + 1 by omega, qfac_succ]
  have e3 : qfac v (p - a) = qfac v (p - (a + 1)) * qn v (((p - (a + 1) : ℕ) : ℤ) + 1) := by
    rw [show p - a = (p - (a + 1)) + 1 by omega, qfac_succ]
  have e4 : qfac v (n - a) = qfac v (n - (a + 1)) * qn v (((n - (a + 1) : ℕ) : ℤ) + 1) := by
    rw [show n - a = (n - (a + 1)) + 1 by omega, qfac_succ]
  have e5 : rf v ((p : ℤ) + a + 1) = qn v ((p : ℤ) + a + 2) * rf v ((p : ℤ) + (a + 1) + 1) := by
    rw [rf_shift hg ((p : ℤ) + a + 1) (by omega)]; congr 2
  have e6 : rf v ((n : ℤ) + a + 1) = qn v ((n : ℤ) + a + 2) * rf v ((n : ℤ) + (a + 1) + 1) := by
    rw [rf_shift hg ((n : ℤ) + a + 1) (by omega)]; congr 2
  rw [e1, e2, e3, e4, e5, e6, qfac_succ]
  -- q-integers as `Q` of monomials in `v, N = v^n, P = v^p, Va = v^a`
  set N : K := v ^ n
  set P : K := v ^ p
  set Va : K := v ^ a with hVa_def
  have hN : N ≠ 0 := pow_ne_zero _ hv
  have hP : P ≠ 0 := pow_ne_zero _ hv
  have hVa : Va ≠ 0 := pow_ne_zero _ hv
  have zn : v ^ (n : ℤ) = N := zpow_natCast v n
  have zp : v ^ (p : ℤ) = P := zpow_natCast v p
  have za : v ^ (a : ℤ) = Va := zpow_natCast v a
  have q1 : qn v (2 * (a : ℕ) + 1 : ℕ) = Q v (v * Va ^ 2) := by
    rw [← Q_pow_eq]; congr 1; rw [show 2 * a + 1 = a + a + 1 by ring, pow_add, pow_add, pow_one]; ring
  have q2 : qn v (2 * (a + 1) + 1 : ℕ) = Q v (v ^ 3 * Va ^ 2) := by
    rw [← Q_pow_eq]; congr 1; rw [show 2 * (a + 1) + 1 = a + a + 3 by ring, pow_add, pow_add]; ring
  have q3 : qn v (((p + a - n : ℕ) : ℤ) + 1) = Q v (v * Va * P / N) := by
    apply qn_mono; rw [zpow_add₀ hv, show ((p + a - n : ℕ) : ℤ) = p + a - n by omega, zpow_sub₀ hv, zpow_add₀ hv,
      zn, zp, za, zpow_one]; ring
  have q4 : qn v (((n + a - p : ℕ) : ℤ) + 1) = Q v (v * Va * N / P) := by
    apply qn_mono; rw [zpow_add₀ hv, show ((n + a - p : ℕ) : ℤ) = n + a - p by omega, zpow_sub₀ hv, zpow_add₀ hv,
      zn, zp, za, zpow_one]; ring
  have q5 : qn v (((p - (a + 1) : ℕ) : ℤ) + 1) = Q v (P / Va) := by
    apply qn_mono; rw [show ((p - (a + 1) : ℕ) : ℤ) + 1 = p - a by omega, zpow_sub₀ hv, zp, za]
  have q6 : qn v (((n - (a + 1) : ℕ) : ℤ) + 1) = Q v (N / Va) := by
    apply qn_mono; rw [show ((n - (a + 1) : ℕ) : ℤ) + 1 = n - a by omega, zpow_sub₀ hv, zn, za]
  have q7 : qn v ((p : ℤ) + a + 2) = Q v (v ^ 2 * P * Va) := by
    apply qn_mono; rw [show (p : ℤ) + a + 2 = p + a + 1 + 1 by ring, zpow_add₀ hv, zpow_add₀ hv, zpow_add₀ hv, zp, za,
      zpow_one]; ring
  have q8 : qn v ((n : ℤ) + a + 2) = Q v (v ^ 2 * N * Va) := by
    apply qn_mono; rw [show (n : ℤ) + a + 2 = n + a + 1 + 1 by ring, zpow_add₀ hv, zpow_add₀ hv, zpow_add₀ hv, zn, za,
      zpow_one]; ring
  have q9 : qn v ((a : ℤ) + 1) = Q v (v * Va) := by apply qn_mono; rw [zpow_add₀ hv, za, zpow_one]; ring
  push_cast at q1 q2 ⊢
  rw [q1, q2, q3, q4, q5, q6, q7, q8, q9]
  have hga : gaC v N P (a + 1) = racGa v N P (v * Va) := by unfold gaC; rw [pow_succ']
  rw [hga]
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · -- the first row of a table with `amin = 0`: `n = p`, and `α₀`
    subst h0
    have hnp : n = p := by omega
    subst hnp
    simp only [alC, if_true]
    have hVa1 : Va = 1 := by rw [hVa_def, pow_zero]
    have hPN : P = N := rfl
    have key := symm_scalar0 v N hv hN hd (by rw [Q_pow_eq]; exact hg 2 (by omega) (by omega))
      (by rw [Q_pow_eq]; exact hg 3 (by omega) (by omega))
    rw [hVa1, hPN]
    simp only [one_pow, mul_one, div_one, Nat.add_sub_cancel_left, qfac_zero] at key ⊢
    rw [show Q v (v * N / N) = Q v v by rw [mul_div_assoc, div_self hN, mul_one],
      show ((-1 : K)) ^ (n + n) = 1 by rw [← two_mul, pow_mul]; simp]
    linear_combination (qfac v (n - (0 + 1)) * qfac v (n - (0 + 1)) * rf v ((n : ℤ) + (0 + 1) + 1)
      * rf v ((n : ℤ) + (0 + 1) + 1)) * key
  · simp only [alC, if_neg (by omega : a ≠ 0)]
    have key := symm_scalar v N P Va hv hN hP hVa hd (Q_two_a_one_ne hg (by omega)) (Q_two_a_two_ne hg (by omega))
      (by rw [show v ^ 3 * Va ^ 2 = v ^ (2 * a + 3) by rw [hVa_def, ← pow_mul]; ring, Q_pow_eq]; exact hg _ (by omega) (by omega))
    linear_combination ((-1 : K) ^ (n + p) * qfac v a ^ 2 * qfac v (p + a - n) * qfac v (n + a - p) * qfac v (p - (a + 1))
      * qfac v (n - (a + 1)) * rf v ((p : ℤ) + (a + 1) + 1) * rf v ((n : ℤ) + (a + 1) + 1)) * key

theorem rf_ne_of_nonneg {v : K} {L : ℕ} (hg : Generic v L) {m : ℤ} (h0 : 0 ≤ m) (hL : m ≤ L) : rf v m ≠ 0 := by
  rw [rf_of_nonneg v h0]; exact inv_ne_zero (qfac_ne_zero hg _ (by omega))

theorem vwpR_ne {v : K} {L : ℕ} (hg : Generic v L) {n p g : ℕ} (hgn : g ≤ n) (hgp : g ≤ p) (hL : n + p + 1 ≤ L) :
    vwpR v n p g ≠ 0 := by
  unfold vwpR
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact qfac_ne_zero hg _ (by omega)
  · exact qfac_ne_zero hg _ (by omega)
  all_goals exact rf_ne_of_nonneg hg (by omega) (by omega)

theorem Wexp_symm (v : K) (n p b : ℕ) : Wexp v n p b = Wexp v p n b := by
  unfold Wexp; rw [add_comm n p]; ring

theorem racF_np_symm (v : K) (n p a b k : ℕ) : racF v n p a b k = racF v p n a b k := by
  unfold racF
  rw [show (p : ℤ) + a + b = ((n : ℤ) + a + b) + ((p : ℤ) + a + b) - (n + a + b) by ring]
  ring_nf

theorem vwpT_symm (v : K) (n p g b : ℕ) : vwpT v n p g b = vwpT v p n g b := by unfold vwpT; ring
theorem vwpR_symm (v : K) (n p g : ℕ) : vwpR v n p g = vwpR v p n g := by
  unfold vwpR; rw [add_comm n p]; ring_nf

/-- The last row is a single term: `S(min n p, b) = F(min n p, b, n + p)`. -/
theorem racS_last (v : K) {n p b : ℕ} : racS v n p (min n p) b = racF v n p (min n p) b (n + p) := by
  unfold racS
  rw [Finset.sum_eq_single (n + p)]
  · intro k _ hk
    unfold racF
    rcases le_total n p with h | h
    · rw [min_eq_left h]
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [rf_of_neg v (show (k : ℤ) - (p + n) < 0 by omega)]; ring
      · rw [rf_of_neg v (show (n : ℤ) + p - k < 0 by omega)]; ring
    · rw [min_eq_right h]
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [rf_of_neg v (show (k : ℤ) - (n + p) < 0 by omega)]; ring
      · rw [rf_of_neg v (show (n : ℤ) + p - k < 0 by omega)]; ring
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- **The last-row term**, for `n ≤ p`: `W(n) W(b) F(n, b, n+p)² = vwpT(b) / vwpR` with `g = p - n`. -/
theorem lastrow_term_le {v : K} {L : ℕ} (hg : Generic v L) {n p b : ℕ} (hnp : n ≤ p) (hb1 : p - n ≤ b) (hb2 : b ≤ n)
    (hL : 2 * (n + p) + 2 ≤ L) :
    Wexp v n p n * Wexp v n p b * racF v n p n b (n + p) ^ 2 = vwpT v n p (p - n) b / vwpR v n p (p - n) := by
  unfold Wexp racF vwpT vwpR
  have hne : ∀ m, m ≤ L → qfac v m ≠ 0 := fun m hm => qfac_ne_zero hg m hm
  -- every reciprocal factorial at a nonnegative argument is an inverse factorial
  have r1 : rf v ((p : ℤ) + n + 1) = (qfac v (p + n + 1))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((p : ℤ) + n + 1 : ℤ).toNat = p + n + 1 by omega]
  have r2 : rf v ((n : ℤ) + n + 1) = (qfac v (n + n + 1))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((n : ℤ) + n + 1 : ℤ).toNat = n + n + 1 by omega]
  have r3 : rf v ((p : ℤ) + b + 1) = (qfac v (p + b + 1))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((p : ℤ) + b + 1 : ℤ).toNat = p + b + 1 by omega]
  have r4 : rf v ((n : ℤ) + b + 1) = (qfac v (n + b + 1))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((n : ℤ) + b + 1 : ℤ).toNat = n + b + 1 by omega]
  have r5 : rf v (((n + p : ℕ) : ℤ) - (n + n)) = (qfac v (p - n))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show (((n + p : ℕ) : ℤ) - (n + n) : ℤ).toNat = p - n by omega]
  have r7 : rf v (((n + p : ℕ) : ℤ) - (p + b)) = (qfac v (n - b))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show (((n + p : ℕ) : ℤ) - (p + b) : ℤ).toNat = n - b by omega]
  have r8 : rf v (((n + p : ℕ) : ℤ) - (n + b)) = (qfac v (p - b))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show (((n + p : ℕ) : ℤ) - (n + b) : ℤ).toNat = p - b by omega]
  have r9 : rf v ((p : ℤ) + n + b - (n + p : ℕ)) = (qfac v (b))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((p : ℤ) + n + b - (n + p : ℕ) : ℤ).toNat = b by omega]
  have r10 : rf v ((n : ℤ) + n + b - (n + p : ℕ)) = (qfac v (n + b - p))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((n : ℤ) + n + b - (n + p : ℕ) : ℤ).toNat = n + b - p by omega]
  have r12 : rf v ((n : ℕ)) = (qfac v (n))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((n : ℕ) : ℤ).toNat = n by omega]
  have r13 : rf v ((p : ℕ)) = (qfac v (p))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((p : ℕ) : ℤ).toNat = p by omega]
  have r14 : rf v ((n : ℤ) - (p - n : ℕ)) = (qfac v (n + n - p))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((n : ℤ) - (p - n : ℕ) : ℤ).toNat = n + n - p by omega]
  have r15 : rf v ((p : ℤ) - (p - n : ℕ)) = (qfac v (n))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((p : ℤ) - (p - n : ℕ) : ℤ).toNat = n by omega]
  have r16 : rf v ((n : ℤ) + p + 1) = (qfac v (n + p + 1))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((n : ℤ) + p + 1 : ℤ).toNat = n + p + 1 by omega]
  have r17 : rf v ((n : ℤ) - b) = (qfac v (n - b))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((n : ℤ) - b : ℤ).toNat = n - b by omega]
  have r18 : rf v ((p : ℤ) - b) = (qfac v (p - b))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((p : ℤ) - b : ℤ).toNat = p - b by omega]
  have r19 : rf v ((b : ℤ) - (p - n : ℕ)) = (qfac v (n + b - p))⁻¹ := by
    rw [rf_of_nonneg _ (by omega), show ((b : ℤ) - (p - n : ℕ) : ℤ).toNat = n + b - p by omega]
  have r6 : rf v (((n + p : ℕ) : ℤ) - (p + n)) = 1 := by
    rw [show ((n + p : ℕ) : ℤ) - (p + n) = 0 by push_cast; ring, rf_zero]
  have r11 : rf v ((n : ℤ) + p - (n + p : ℕ)) = 1 := by
    rw [show (n : ℤ) + p - ((n + p : ℕ) : ℤ) = 0 by push_cast; ring, rf_zero]
  rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19]
  -- the arguments as `hpref` and the closed forms write them
  rw [show p + n - n = p by omega, show n - n = 0 by omega, qfac_zero, show b + (p - n) = p + b - n by omega,
    show n + p - (p - n) = n + n by omega, show p + n + 1 = n + p + 1 by ring]
  have h2n1 : qfac v (n + n + 1) = qfac v (n + n) * qn v (2 * n + 1) := by
    rw [qfac_succ]; push_cast; ring_nf
  rw [h2n1]
  have hev : ∀ k : ℕ, ((-1 : K)) ^ (k * 2) = 1 := fun k => by rw [mul_comm, pow_mul]; simp
  have hev4 : ∀ k : ℕ, ((-1 : K)) ^ (k * 4) = 1 := fun k => by rw [mul_comm, pow_mul]; norm_num
  field_simp [hne n (by omega), hne p (by omega), hne b (by omega), hne (p - n) (by omega), hne (n - b) (by omega),
    hne (p - b) (by omega), hne (n + b - p) (by omega), hne (p + b - n) (by omega), hne (n + n - p) (by omega),
    hne (n + n) (by omega), hne (n + p + 1) (by omega), hne (n + b + 1) (by omega), hne (p + b + 1) (by omega),
    qn_int_ne hg (m := 2 * n + 1) (by omega) (by omega)]
  ring_nf
  simp only [hev4, mul_one]


/-- **The last-row term** in general: with `amin = |n - p|` and `amin ≤ b ≤ min n p`,
`W(min n p) W(b) F(min n p, b, n+p)² = vwpT(b) / vwpR`. -/
theorem lastrow_term {v : K} {L : ℕ} (hg : Generic v L) {n p amin b : ℕ}
    (hamin : amin = n - p ∨ amin = p - n) (hlo1 : n ≤ p + amin) (hlo2 : p ≤ n + amin)
    (hb1 : amin ≤ b) (hb2 : b ≤ min n p) (hL : 2 * (n + p) + 2 ≤ L) :
    Wexp v n p (min n p) * Wexp v n p b * racF v n p (min n p) b (n + p) ^ 2
      = vwpT v n p amin b / vwpR v n p amin := by
  rcases le_total n p with h | h
  · rw [min_eq_left h] at hb2 ⊢
    obtain rfl : amin = p - n := by omega
    exact lastrow_term_le hg h hb1 hb2 hL
  · rw [min_eq_right h] at hb2 ⊢
    obtain rfl : amin = n - p := by omega
    rw [Wexp_symm v n p p, Wexp_symm v n p b, racF_np_symm, vwpT_symm, vwpR_symm, add_comm n p]
    exact lastrow_term_le hg h hb1 hb2 (by omega)

theorem loop_ne {A : K} {L : ℕ} (hg : Generic (A ^ 2) L) {m : ℕ} (hm : m + 1 ≤ L) : Engine.loop A m ≠ 0 := by
  rw [engine_loop_eq]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (qn_int_ne hg (by omega) (by omega))

theorem theta_nn_ne {A : K} {L : ℕ} (hg : Generic (A ^ 2) L) {n b : ℕ} (hb : b ≤ n) (hL : n + b + 1 ≤ L) :
    Engine.theta A n n (2 * b) ≠ 0 := by
  rw [theta_nn A hb]
  have h := fun {m : ℕ} (hm : m ≤ L) => engine_qfact_ne hg (A := A) hm
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (h (by omega))) (h (by omega))) (h (by omega))) (h (by omega)))
    (mul_ne_zero (mul_ne_zero (h (by omega)) (h (by omega))) (h (by omega)))

theorem theta_nj_ne {A : K} {L : ℕ} (hg : Generic (A ^ 2) L) {n j p b : ℕ} (hp : n + j = 2 * p)
    (hb1 : n ≤ p + b) (hb2 : p ≤ n + b) (hb3 : b ≤ p) (hL : 2 * (n + p) + 1 ≤ L) :
    Engine.theta A n j (2 * b) ≠ 0 := by
  rw [theta_nj A hp hb1 hb2 hb3]
  have h := fun {m : ℕ} (hm : m ≤ L) => engine_qfact_ne hg (A := A) hm
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (h (by omega))) (h (by omega))) (h (by omega))) (h (by omega)))
    (mul_ne_zero (mul_ne_zero (h (by omega)) (h (by omega))) (h (by omega)))

/-- The normalisation constant `c = 1 / ([n]!³ [j]!)`. -/
noncomputable def cN (A : K) (n j : ℕ) : K := (Engine.qfact A n)⁻¹ ^ 3 * (Engine.qfact A j)⁻¹

/-- `gB(b)² · g[2b] = c² · W(b)`: the column prefactor squared, against the engine `g`, is the weight. -/
theorem gB_sq_normG {A : K} {L : ℕ} (hg : Generic (A ^ 2) L) {n j p b : ℕ} (hp : n + j = 2 * p)
    (hb1 : n ≤ p + b) (hb2 : p ≤ n + b) (hb3 : b ≤ p) (hb4 : b ≤ n) (hL : 2 * (n + p) + 1 ≤ L) :
    gB A n j p b ^ 2 * (Engine.theta A n j (2 * b) * Engine.theta A n n (2 * b) / Engine.loop A (2 * b))
      = cN A n j ^ 2 * Wt A n j p b := by
  have h1 := theta_nn_ne hg hb4 (L := L) (by omega)
  have h2 := theta_nj_ne hg hp hb1 hb2 hb3 (L := L) hL
  have h3 := loop_ne hg (A := A) (m := 2 * b) (L := L) (by omega)
  unfold gB Wt fA cN
  field_simp

/-- `W(b) = fA(b)² · normD(b)`. -/
theorem Wt_eq_normD (A : K) (n j p b : ℕ) :
    Wt A n j p b = fA A n p b ^ 2 * (Engine.loop A (2 * b) / (Engine.theta A n n (2 * b) * Engine.theta A n j (2 * b))) := by
  unfold Wt; ring

end Table
end JonesRec

-- No `sorry`: each prints only Lean's three standard axioms.
#print axioms JonesRec.Table.Wt_eq
#print axioms JonesRec.Table.symW
#print axioms JonesRec.Table.lastrow_term
#print axioms JonesRec.Table.gB_sq_normG
