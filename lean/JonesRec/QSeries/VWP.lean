import JonesRec.QSeries.Basic

/-!
# A terminating very-well-poised 6φ5 sum, by a WZ certificate

    Σ_b [2b+1] [b+g]! / ([n+b+1]! [p+b+1]! [n-b]! [p-b]! [b-g]!)
        = [g]! [n+p-g]! / ([n]! [p]! [n-g]! [p-g]! [n+p+1]!)

for all `n p g : ℕ` at a generic point.  This is the normalisation `λ = 1` of the 6j involution
(`lean/certificates/README.md`, part (3)): substituted at `g = |n - p|` the right side collapses and `U² = I`.

The proof is Wilf–Zeilberger in `n`.  With `c₁ = [n+1][n+1-g][n+p+2]` and `c₀ = [n+p+1-g]`,

    c₁ T(n+1, b) - c₀ T(n, b) = H(b+1) - H(b)                                    (`wz_step`)

with `H` the summand times the certificate `Q(v^b)` found in `lean/certificates/wzsym.sage`.  Every term is a
q-integer polynomial times one envelope of reciprocal factorials (the shift rule `rf m = [m+1] rf (m+1)`), so the
step is the rational-function identity `wz_scalar`, which `ring` checks.  Telescoping gives `c₁ S(n+1) = c₀ S(n)`,
the right side satisfies the same relation, and the base case `n = g` is one term.
-/

namespace JonesRec
namespace QSeries

variable {K : Type*} [Field K]

/-- The certificate's numerator, a Laurent polynomial in `X = v^b` with `P = v^p`, `G = v^g`. -/
noncomputable def wzQ (v P G X : K) : K :=
  -G ^ 2 / X ^ 3 + (v ^ 2 * P ^ 2 * G ^ 2 + G ^ 2 + 1) / X - (v ^ 2 * P ^ 2 * G ^ 2 + v ^ 2 * P ^ 2 + 1) * X
    + v ^ 2 * P ^ 2 * X ^ 3

theorem wzQ_root (v P G : K) (hG : G ≠ 0) : wzQ v P G G = 0 := by
  unfold wzQ; field_simp; ring

/-- **The WZ step as a rational-function identity** in the independent atoms `X = v^b`, `N = v^n`, `P = v^p`,
`G = v^g` (checked in `lean/certificates/wzsym.sage`). -/
theorem wz_scalar (v X N P G : K) (hv : v ≠ 0) (hX : X ≠ 0) (hN : N ≠ 0) (hP : P ≠ 0) (hG : G ≠ 0)
    (hd : v - v⁻¹ ≠ 0) :
    (Q v (v * N) * Q v (v * N / G) * Q v (v ^ 2 * N * P)) * (Q v (v * X ^ 2) * Q v (v ^ 2 * P * X) * Q v (v * X / G))
      - Q v (v * N * P / G) * (Q v (v * X ^ 2) * Q v (v ^ 2 * N * X) * Q v (v ^ 2 * P * X) * Q v (v * N / X)
          * Q v (v * X / G))
    = -1 / ((v - v⁻¹) ^ 3 * v * P * G) * (wzQ v P G (v * X) * Q v (v * X * G) * Q v (v * N / X) * Q v (P / X)
        - wzQ v P G X * Q v (v ^ 2 * N * X) * Q v (v ^ 2 * P * X) * Q v (v * X / G)) := by
  have hd' : v ^ 2 - 1 ≠ 0 := by
    intro h; apply hd; field_simp; linear_combination h
  unfold Q wzQ
  field_simp
  ring

/-! ### The sum, its terms, and the envelope -/

variable (v : K)

/-- The summand `[2b+1] [b+g]! / ([n+b+1]! [p+b+1]! [n-b]! [p-b]! [b-g]!)`. -/
noncomputable def vwpT (n p g b : ℕ) : K :=
  qn v (2 * (b : ℤ) + 1) * qfac v (b + g) * rf v ((n : ℤ) + b + 1) * rf v ((p : ℤ) + b + 1)
    * rf v ((n : ℤ) - b) * rf v ((p : ℤ) - b) * rf v ((b : ℤ) - g)

/-- The sum, over `b < M`. -/
noncomputable def vwpS (n p g M : ℕ) : K := ∑ b ∈ Finset.range M, vwpT v n p g b

/-- The closed form `[g]! [n+p-g]! / ([n]! [p]! [n-g]! [p-g]! [n+p+1]!)`. -/
noncomputable def vwpR (n p g : ℕ) : K :=
  qfac v g * qfac v (n + p - g) * rf v n * rf v p * rf v ((n : ℤ) - g) * rf v ((p : ℤ) - g) * rf v ((n : ℤ) + p + 1)

/-- The common envelope every term of the WZ step is a multiple of. -/
noncomputable def vwpE (n p g b : ℕ) : K :=
  qfac v (b + g) * rf v ((n : ℤ) + b + 2) * rf v ((p : ℤ) + b + 2) * rf v ((n : ℤ) + 1 - b) * rf v ((p : ℤ) - b)
    * rf v ((b : ℤ) + 1 - g)

/-- The WZ certificate term: the summand with `[2b+1]` removed and the `[n-b]!` slot shifted, times `Q(v^b)`. -/
noncomputable def vwpH (n p g b : ℕ) : K :=
  -1 / ((v - v⁻¹) ^ 3 * v * v ^ p * v ^ g) * wzQ v (v ^ p) (v ^ g) (v ^ b)
    * (qfac v (b + g) * rf v ((n : ℤ) + b + 1) * rf v ((p : ℤ) + b + 1) * rf v ((n : ℤ) + 1 - b)
      * rf v ((p : ℤ) - b) * rf v ((b : ℤ) - g))

variable {v}

/-- The q-integer of an integer linear form is `Q` of the corresponding monomial in the atoms. -/
theorem qn_mono (m : ℤ) (z : K) (hz : v ^ m = z) : qn v m = Q v z := by
  rw [qn_eq_Q, hz]

variable {L : ℕ}

/-! ### Every term of the WZ step as a multiple of the envelope -/

theorem vwpT_eq (hg : Generic v L) {n p g b : ℕ} (hL : n + p + b + 3 ≤ L) :
    vwpT v n p g b = qn v (2 * (b : ℤ) + 1) * qn v ((n : ℤ) + b + 2) * qn v ((p : ℤ) + b + 2)
      * qn v ((n : ℤ) + 1 - b) * qn v ((b : ℤ) + 1 - g) * vwpE v n p g b := by
  unfold vwpT vwpE
  rw [rf_shift hg ((n : ℤ) + b + 1) (by omega), rf_shift hg ((p : ℤ) + b + 1) (by omega),
    rf_shift hg ((n : ℤ) - b) (by omega), rf_shift hg ((b : ℤ) - g) (by omega)]
  rw [show (n : ℤ) + b + 1 + 1 = n + b + 2 by ring, show (p : ℤ) + b + 1 + 1 = p + b + 2 by ring,
    show (n : ℤ) - b + 1 = n + 1 - b by ring, show (b : ℤ) - g + 1 = b + 1 - g by ring]
  ring

theorem vwpT_succ_eq (hg : Generic v L) {n p g b : ℕ} (hL : n + p + b + 3 ≤ L) :
    vwpT v (n + 1) p g b = qn v (2 * (b : ℤ) + 1) * qn v ((p : ℤ) + b + 2) * qn v ((b : ℤ) + 1 - g)
      * vwpE v n p g b := by
  unfold vwpT vwpE
  push_cast
  rw [rf_shift hg ((p : ℤ) + b + 1) (by omega), rf_shift hg ((b : ℤ) - g) (by omega)]
  rw [show (n : ℤ) + 1 + b + 1 = n + b + 2 by ring, show (p : ℤ) + b + 1 + 1 = p + b + 2 by ring,
    show (b : ℤ) - g + 1 = b + 1 - g by ring]
  ring

theorem vwpH_eq (hg : Generic v L) {n p g b : ℕ} (hL : n + p + b + 3 ≤ L) :
    vwpH v n p g b = -1 / ((v - v⁻¹) ^ 3 * v * v ^ p * v ^ g) * wzQ v (v ^ p) (v ^ g) (v ^ b)
      * qn v ((n : ℤ) + b + 2) * qn v ((p : ℤ) + b + 2) * qn v ((b : ℤ) + 1 - g) * vwpE v n p g b := by
  unfold vwpH vwpE
  rw [rf_shift hg ((n : ℤ) + b + 1) (by omega), rf_shift hg ((p : ℤ) + b + 1) (by omega),
    rf_shift hg ((b : ℤ) - g) (by omega)]
  rw [show (n : ℤ) + b + 1 + 1 = n + b + 2 by ring, show (p : ℤ) + b + 1 + 1 = p + b + 2 by ring,
    show (b : ℤ) - g + 1 = b + 1 - g by ring]
  ring

theorem vwpH_succ_eq (hg : Generic v L) {n p g b : ℕ} (hL : n + p + b + 3 ≤ L) :
    vwpH v n p g (b + 1) = -1 / ((v - v⁻¹) ^ 3 * v * v ^ p * v ^ g) * wzQ v (v ^ p) (v ^ g) (v ^ b * v)
      * qn v ((b : ℤ) + g + 1) * qn v ((n : ℤ) + 1 - b) * qn v ((p : ℤ) - b) * vwpE v n p g b := by
  unfold vwpH vwpE
  rw [show b + 1 + g = (b + g) + 1 by ring, qfac_succ, pow_succ]
  push_cast
  rw [rf_shift hg ((n : ℤ) + 1 - (b + 1)) (by omega), rf_shift hg ((p : ℤ) - (b + 1)) (by omega)]
  rw [show (n : ℤ) + (b + 1) + 1 = n + b + 2 by ring, show (p : ℤ) + (b + 1) + 1 = p + b + 2 by ring,
    show (n : ℤ) + 1 - (b + 1) + 1 = n + 1 - b by ring, show (p : ℤ) - (b + 1) + 1 = p - b by ring,
    show ((b : ℤ) + 1) - g = b + 1 - g by ring]
  ring

/-! ### The WZ step -/

theorem vpow_int_nat (a : ℕ) : v ^ (a : ℤ) = v ^ a := zpow_natCast v a

/-- **The WZ step, pointwise in `b`**: `c₁ T(n+1, b) - c₀ T(n, b) = H(b+1) - H(b)`. -/
theorem vwp_step (hv : v ≠ 0) (hg : Generic v L) (h1 : 1 ≤ L) {n p g b : ℕ} (hL : n + p + b + 3 ≤ L) :
    qn v ((n : ℤ) + 1) * qn v ((n : ℤ) + 1 - g) * qn v ((n : ℤ) + p + 2) * vwpT v (n + 1) p g b
      - qn v ((n : ℤ) + p + 1 - g) * vwpT v n p g b
    = vwpH v n p g (b + 1) - vwpH v n p g b := by
  have hd : v - v⁻¹ ≠ 0 := by
    have := hg 1 le_rfl h1
    intro h0; apply this; simp [qn, h0]
  rw [vwpT_succ_eq hg hL, vwpT_eq hg hL, vwpH_succ_eq hg hL, vwpH_eq hg hL]
  set X : K := v ^ b
  set N : K := v ^ n
  set P : K := v ^ p
  set G : K := v ^ g
  have hX : X ≠ 0 := pow_ne_zero _ hv
  have hN : N ≠ 0 := pow_ne_zero _ hv
  have hP : P ≠ 0 := pow_ne_zero _ hv
  have hG : G ≠ 0 := pow_ne_zero _ hv
  -- every q-integer is Q of a monomial in the atoms
  have zb : v ^ (b : ℤ) = X := vpow_int_nat b
  have zn : v ^ (n : ℤ) = N := vpow_int_nat n
  have zp : v ^ (p : ℤ) = P := vpow_int_nat p
  have zg : v ^ (g : ℤ) = G := vpow_int_nat g
  have q1 : qn v ((n : ℤ) + 1) = Q v (v * N) := qn_mono _ _ (by rw [zpow_add₀ hv, zn, zpow_one, mul_comm])
  have q2 : qn v ((n : ℤ) + 1 - g) = Q v (v * N / G) :=
    qn_mono _ _ (by rw [zpow_sub₀ hv, zpow_add₀ hv, zn, zg, zpow_one, mul_comm])
  have q3 : qn v ((n : ℤ) + p + 2) = Q v (v ^ 2 * N * P) :=
    qn_mono _ _ (by rw [show (n : ℤ) + p + 2 = n + p + 1 + 1 by ring, zpow_add₀ hv, zpow_add₀ hv, zpow_add₀ hv, zn, zp, zpow_one]; ring)
  have q4 : qn v ((n : ℤ) + p + 1 - g) = Q v (v * N * P / G) :=
    qn_mono _ _ (by rw [zpow_sub₀ hv, zpow_add₀ hv, zpow_add₀ hv, zn, zp, zg, zpow_one]; ring)
  have q5 : qn v (2 * (b : ℤ) + 1) = Q v (v * X ^ 2) :=
    qn_mono _ _ (by rw [show 2 * (b : ℤ) + 1 = b + b + 1 by ring, zpow_add₀ hv, zpow_add₀ hv, zb, zpow_one]; ring)
  have q6 : qn v ((p : ℤ) + b + 2) = Q v (v ^ 2 * P * X) :=
    qn_mono _ _ (by rw [show (p : ℤ) + b + 2 = p + b + 1 + 1 by ring, zpow_add₀ hv, zpow_add₀ hv, zpow_add₀ hv, zp, zb, zpow_one]; ring)
  have q7 : qn v ((b : ℤ) + 1 - g) = Q v (v * X / G) :=
    qn_mono _ _ (by rw [zpow_sub₀ hv, zpow_add₀ hv, zb, zg, zpow_one, mul_comm])
  have q8 : qn v ((n : ℤ) + b + 2) = Q v (v ^ 2 * N * X) :=
    qn_mono _ _ (by rw [show (n : ℤ) + b + 2 = n + b + 1 + 1 by ring, zpow_add₀ hv, zpow_add₀ hv, zpow_add₀ hv, zn, zb, zpow_one]; ring)
  have q9 : qn v ((n : ℤ) + 1 - b) = Q v (v * N / X) :=
    qn_mono _ _ (by rw [zpow_sub₀ hv, zpow_add₀ hv, zn, zb, zpow_one, mul_comm])
  have q10 : qn v ((b : ℤ) + g + 1) = Q v (v * X * G) :=
    qn_mono _ _ (by rw [zpow_add₀ hv, zpow_add₀ hv, zb, zg, zpow_one]; ring)
  have q11 : qn v ((p : ℤ) - b) = Q v (P / X) := qn_mono _ _ (by rw [zpow_sub₀ hv, zp, zb])
  rw [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11]
  have key := wz_scalar v X N P G hv hX hN hP hG hd
  rw [show X * v = v * X by ring]
  linear_combination vwpE v n p g b * key

/-! ### Telescoping and induction -/

theorem vwpT_of_lt_g {n p g b : ℕ} (hb : b < g) : vwpT v n p g b = 0 := by
  unfold vwpT; rw [rf_of_neg v (show (b : ℤ) - g < 0 by omega), mul_zero]

theorem vwpT_of_gt {n p g b : ℕ} (hb : n < b) : vwpT v n p g b = 0 := by
  unfold vwpT; rw [rf_of_neg v (show (n : ℤ) - b < 0 by omega)]; ring

theorem vwpH_zero {n p g : ℕ} : vwpH v n p g 0 = 0 := by
  unfold vwpH
  rcases Nat.eq_zero_or_pos g with rfl | hg0
  · simp [wzQ_root v (v ^ p) (1 : K) one_ne_zero]
  · rw [rf_of_neg v (show ((0 : ℕ) : ℤ) - g < 0 by omega)]; ring

theorem vwpH_of_gt {n p g b : ℕ} (hb : n + 1 < b) : vwpH v n p g b = 0 := by
  unfold vwpH; rw [rf_of_neg v (show (n : ℤ) + 1 - b < 0 by omega)]; ring

/-- The sum over its natural range `b ≤ n + 1` (every term with `b > n` vanishes). -/
noncomputable def vwpSum (v : K) (n p g : ℕ) : K := ∑ b ∈ Finset.range (n + 2), vwpT v n p g b

theorem vwpSum_succ_eq {n p g : ℕ} :
    ∑ b ∈ Finset.range (n + 2), vwpT v (n + 1) p g b = vwpSum v (n + 1) p g := by
  unfold vwpSum
  rw [show n + 1 + 2 = (n + 2) + 1 by ring, Finset.sum_range_succ (fun b => vwpT v (n + 1) p g b) (n + 2),
    vwpT_of_gt (show n + 1 < n + 2 by omega), add_zero]

/-- **Telescoping**: `c₁ S(n+1) = c₀ S(n)`. -/
theorem vwpSum_rec (hv : v ≠ 0) (hg : Generic v L) (h1 : 1 ≤ L) {n p g : ℕ} (hL : 2 * n + p + 5 ≤ L) :
    qn v ((n : ℤ) + 1) * qn v ((n : ℤ) + 1 - g) * qn v ((n : ℤ) + p + 2) * vwpSum v (n + 1) p g
      = qn v ((n : ℤ) + p + 1 - g) * vwpSum v n p g := by
  rw [← vwpSum_succ_eq, ← sub_eq_zero, vwpSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hstep : ∀ b ∈ Finset.range (n + 2),
      qn v ((n : ℤ) + 1) * qn v ((n : ℤ) + 1 - g) * qn v ((n : ℤ) + p + 2) * vwpT v (n + 1) p g b
        - qn v ((n : ℤ) + p + 1 - g) * vwpT v n p g b = vwpH v n p g (b + 1) - vwpH v n p g b := by
    intro b hb
    exact vwp_step hv hg h1 (by rw [Finset.mem_range] at hb; omega)
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun b => vwpH v n p g b), vwpH_of_gt (by omega),
    vwpH_zero, sub_zero]

/-- The closed form satisfies the same relation. -/
theorem vwpR_rec (hg : Generic v L) {n p g : ℕ} (hng : g ≤ n) (hL : n + p + 3 ≤ L) :
    qn v ((n : ℤ) + 1) * qn v ((n : ℤ) + 1 - g) * qn v ((n : ℤ) + p + 2) * vwpR v (n + 1) p g
      = qn v ((n : ℤ) + p + 1 - g) * vwpR v n p g := by
  unfold vwpR
  rw [show n + 1 + p - g = (n + p - g) + 1 by omega, qfac_succ, rf_shift hg (n : ℤ) (by omega),
    rf_shift hg ((n : ℤ) - g) (by omega), rf_shift hg ((n : ℤ) + p + 1) (by omega)]
  push_cast
  rw [show ((n + p - g : ℕ) : ℤ) = (n : ℤ) + p - g by omega]
  rw [show (n : ℤ) - g + 1 = n + 1 - g by ring, show (n : ℤ) + p + 1 + 1 = n + p + 2 by ring,
    show (n : ℤ) + p - g + 1 = n + p + 1 - g by ring, show (n : ℤ) + 1 + p + 1 = n + p + 2 by ring,
    show (n : ℤ) + 1 - g = n + 1 - g by ring]
  ring

theorem qfac_mul_rf (hg : Generic v L) {m : ℕ} (hm : m ≤ L) : qfac v m * rf v m = 1 := by
  rw [rf_of_nonneg v (by omega), Int.toNat_natCast, mul_inv_cancel₀ (qfac_ne_zero hg m hm)]

/-- The base case `n = g`: one term. -/
theorem vwpSum_base (hg : Generic v L) {p g : ℕ} (hL : 2 * g + p + 3 ≤ L) : vwpSum v g p g = vwpR v g p g := by
  unfold vwpSum
  rw [Finset.sum_eq_single g]
  · unfold vwpT vwpR
    have h2 : qn v (2 * (g : ℤ) + 1) * qfac v (g + g) * rf v ((g : ℤ) + g + 1) = 1 := by
      have := qfac_mul_rf hg (m := g + g + 1) (by omega)
      rw [qfac_succ] at this
      push_cast at this
      rw [show 2 * (g : ℤ) + 1 = (g : ℤ) + g + 1 by ring]
      linear_combination this
    have hp : qfac v p * rf v (p : ℤ) = 1 := qfac_mul_rf hg (by omega)
    have hgg : qfac v g * rf v (g : ℤ) = 1 := qfac_mul_rf hg (by omega)
    simp only [sub_self, rf_zero, mul_one, Nat.add_sub_cancel_left]
    calc qn v (2 * (g : ℤ) + 1) * qfac v (g + g) * rf v ((g : ℤ) + g + 1) * rf v ((p : ℤ) + g + 1) * rf v ((p : ℤ) - g)
        = (qn v (2 * (g : ℤ) + 1) * qfac v (g + g) * rf v ((g : ℤ) + g + 1)) * rf v ((p : ℤ) + g + 1)
          * rf v ((p : ℤ) - g) := by ring
      _ = (qfac v g * rf v (g : ℤ)) * (qfac v p * rf v (p : ℤ)) * rf v ((p : ℤ) - g) * rf v ((g : ℤ) + p + 1) := by
          rw [h2, hgg, hp, show (g : ℤ) + p + 1 = p + g + 1 by ring]; ring
      _ = _ := by ring
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with h | h
    · exact vwpT_of_lt_g h
    · exact vwpT_of_gt h
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- The sum from the base case up, for `n ≥ g`. -/
theorem vwp_sum_of_le (hv : v ≠ 0) (hg : Generic v L) {p g : ℕ} :
    ∀ n, g ≤ n → 2 * n + 2 * p + 6 ≤ L → vwpSum v n p g = vwpR v n p g := by
  intro n hng
  induction n, hng using Nat.le_induction with
  | base => intro hL; exact vwpSum_base hg (by omega)
  | succ m hm ih =>
    intro hL
    have ihm := ih (by omega)
    have h1 : 1 ≤ L := by omega
    have hc : qn v ((m : ℤ) + 1) * qn v ((m : ℤ) + 1 - g) * qn v ((m : ℤ) + p + 2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · have := hg (m + 1) (by omega) (by omega); simpa using this
      · have := hg (m + 1 - g) (by omega) (by omega)
        rwa [show (((m + 1 - g : ℕ)) : ℤ) = (m : ℤ) + 1 - g by omega] at this
      · have := hg (m + p + 2) (by omega) (by omega); simpa using this
    apply mul_left_cancel₀ hc
    rw [vwpSum_rec hv hg h1 (by omega), vwpR_rec hg hm (by omega), ihm]

/-- **The very-well-poised 6φ5 sum**, for all `n p g` at a point generic up to `2n + 2p + 6`:
`Σ_b [2b+1] [b+g]! / ([n+b+1]! [p+b+1]! [n-b]! [p-b]! [b-g]!) = [g]! [n+p-g]! / ([n]! [p]! [n-g]! [p-g]! [n+p+1]!)`. -/
theorem vwp_sum (hv : v ≠ 0) (hg : Generic v L) {n p g : ℕ} (hL : 2 * n + 2 * p + 6 ≤ L) :
    vwpSum v n p g = vwpR v n p g := by
  rcases lt_or_ge n g with hng | hng
  · have hS : vwpSum v n p g = 0 := by
      unfold vwpSum
      refine Finset.sum_eq_zero fun b _ => ?_
      rcases lt_or_ge b g with h | h
      · exact vwpT_of_lt_g h
      · exact vwpT_of_gt (by omega)
    rw [hS]; unfold vwpR; rw [rf_of_neg v (show (n : ℤ) - g < 0 by omega)]; ring
  · exact vwp_sum_of_le hv hg n hng hL

/-- Over `b = amin + k`, `k < d`, with `amin = g` and `amin + d = min n p + 1`, the sum of `vwpT` is the whole
`vwpSum`: every term outside that range vanishes. -/
theorem vwpT_sum_cols (v : K) {n p g d : ℕ} (hd : g + d = min n p + 1) :
    ∑ k : Fin d, vwpT v n p g (g + k) = vwpSum v n p g := by
  unfold vwpSum
  rw [Fin.sum_univ_eq_sum_range (fun k => vwpT v n p g (g + k)) d, show d = (g + d) - g by omega,
    ← Finset.sum_Ico_eq_sum_range (vwpT v n p g) g (g + d)]
  apply Finset.sum_subset
  · intro b hb; rw [Finset.mem_Ico] at hb; rw [Finset.mem_range]; omega
  · intro b _ hb
    rw [Finset.mem_Ico] at hb
    rcases lt_or_ge b g with h | h
    · exact vwpT_of_lt_g h
    · rcases lt_or_ge n b with h' | h'
      · exact vwpT_of_gt h'
      · unfold vwpT; rw [rf_of_neg v (show (p : ℤ) - b < 0 by omega)]; ring

end QSeries
end JonesRec

#print axioms JonesRec.QSeries.wz_scalar
#print axioms JonesRec.QSeries.vwp_step
#print axioms JonesRec.QSeries.vwp_sum
