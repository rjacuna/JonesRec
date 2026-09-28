import JonesRec.QSeries.RacahCert

/-!
# The three-term recurrence of Racah's sum

`S(a, b) = Σ_k F(a, b, k)` with

    F(a, b, k) = (-1)^k [k+1]! rf(k-A1) rf(k-A2) rf(k-A3) rf(k-A4) rf(B1-k) rf(B2-k) rf(B3-k),
    A = (n+a, p+a, p+b, n+b),    B = (p+a+b, n+a+b, n+p),

is Racah's sum for the tetrahedron `tet(n, 2p-n, 2a, n, n, 2b)`, with no bounds: `rf` vanishes on negative
arguments.  For `a ≥ 1`,

    x(b) S(a) = α'(a) S(a+1) + β'(a) S(a) + γ'(a) S(a-1)                                   (`racah_rec`)

by telescoping in `k` with the certificate of `RacahCert.lean`: each of the five terms is a q-integer polynomial
times the envelope `racE`, and the identity of coefficients is `racah_scalar`.
-/

namespace JonesRec
namespace QSeries

variable {K : Type*} [Field K] (v : K)

/-- Racah's summand. -/
noncomputable def racF (n p a b k : ℕ) : K :=
  (-1) ^ k * qfac v (k + 1) * rf v ((k : ℤ) - (n + a)) * rf v ((k : ℤ) - (p + a)) * rf v ((k : ℤ) - (p + b))
    * rf v ((k : ℤ) - (n + b)) * rf v ((p : ℤ) + a + b - k) * rf v ((n : ℤ) + a + b - k) * rf v ((n : ℤ) + p - k)

/-- Racah's sum; every term with `k > n + p` vanishes. -/
noncomputable def racS (n p a b : ℕ) : K := ∑ k ∈ Finset.range (n + p + 1), racF v n p a b k

/-- The envelope: every factorial slot at the largest argument any term of the telescoping uses. -/
noncomputable def racE (n p a b k : ℕ) : K :=
  (-1) ^ k * qfac v (k + 1) * rf v ((k : ℤ) - (n + a) + 1) * rf v ((k : ℤ) - (p + a) + 1)
    * rf v ((k : ℤ) - (p + b)) * rf v ((k : ℤ) - (n + b)) * rf v ((p : ℤ) + a + b + 1 - k)
    * rf v ((n : ℤ) + a + b + 1 - k) * rf v ((n : ℤ) + p - k)

/-- The certificate term `G(k)`: `κ q(v^k) / v^{2k}` times the summand with the `A3`, `A4` slots down one and the
`B1`, `B2` slots up one. -/
noncomputable def racG (n p a b k : ℕ) : K :=
  racKappa v (v ^ n) (v ^ p) (v ^ a) (v ^ b) * racQ v (v ^ n) (v ^ p) (v ^ a) (v ^ b) (v ^ k) / (v ^ k) ^ 2
    * ((-1) ^ k * qfac v (k + 1) * rf v ((k : ℤ) - (n + a)) * rf v ((k : ℤ) - (p + a))
      * rf v ((k : ℤ) - (p + b) - 1) * rf v ((k : ℤ) - (n + b) - 1) * rf v ((p : ℤ) + a + b + 1 - k)
      * rf v ((n : ℤ) + a + b + 1 - k) * rf v ((n : ℤ) + p - k))

variable {v} {L : ℕ}

/-! ### The five terms as multiples of the envelope -/

section Decomp

variable (hg : Generic v L) {n p a b k : ℕ} (hL : 2 * n + 2 * p + a + b + k + 4 ≤ L)
include hg hL

theorem racF_eq : racF v n p a b k = qn v ((k : ℤ) - (n + a) + 1) * qn v ((k : ℤ) - (p + a) + 1)
    * qn v ((p : ℤ) + a + b + 1 - k) * qn v ((n : ℤ) + a + b + 1 - k) * racE v n p a b k := by
  unfold racF racE
  rw [rf_shift hg ((k : ℤ) - (n + a)) (by omega), rf_shift hg ((k : ℤ) - (p + a)) (by omega),
    rf_shift hg ((p : ℤ) + a + b - k) (by omega), rf_shift hg ((n : ℤ) + a + b - k) (by omega)]
  rw [show (p : ℤ) + a + b - k + 1 = p + a + b + 1 - k by ring, show (n : ℤ) + a + b - k + 1 = n + a + b + 1 - k by ring]
  ring

theorem racF_succ_eq : racF v n p (a + 1) b k = qn v ((k : ℤ) - (n + a)) * qn v ((k : ℤ) - (n + a) + 1)
    * qn v ((k : ℤ) - (p + a)) * qn v ((k : ℤ) - (p + a) + 1) * racE v n p a b k := by
  unfold racF racE
  push_cast
  rw [rf_shift hg ((k : ℤ) - (n + (a + 1))) (by omega), rf_shift hg ((k : ℤ) - (n + (a + 1)) + 1) (by omega),
    rf_shift hg ((k : ℤ) - (p + (a + 1))) (by omega), rf_shift hg ((k : ℤ) - (p + (a + 1)) + 1) (by omega)]
  rw [show (k : ℤ) - (n + (a + 1)) + 1 = k - (n + a) by ring, show (k : ℤ) - (n + a) + 1 = k - (n + a) + 1 by ring,
    show (k : ℤ) - (p + (a + 1)) + 1 = k - (p + a) by ring,
    show (p : ℤ) + (a + 1) + b - k = p + a + b + 1 - k by ring, show (n : ℤ) + (a + 1) + b - k = n + a + b + 1 - k by ring]
  ring

theorem racF_pred_eq (ha : 1 ≤ a) : racF v n p (a - 1) b k = qn v ((p : ℤ) + a + b - k) * qn v ((p : ℤ) + a + b + 1 - k)
    * qn v ((n : ℤ) + a + b - k) * qn v ((n : ℤ) + a + b + 1 - k) * racE v n p a b k := by
  unfold racF racE
  rw [show ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 by omega]
  rw [rf_shift hg ((p : ℤ) + (a - 1) + b - k) (by omega), rf_shift hg ((p : ℤ) + (a - 1) + b - k + 1) (by omega),
    rf_shift hg ((n : ℤ) + (a - 1) + b - k) (by omega), rf_shift hg ((n : ℤ) + (a - 1) + b - k + 1) (by omega)]
  rw [show (k : ℤ) - (n + (a - 1)) = k - (n + a) + 1 by ring, show (k : ℤ) - (p + (a - 1)) = k - (p + a) + 1 by ring,
    show (p : ℤ) + (a - 1) + b - k + 1 = p + a + b - k by ring, show (p : ℤ) + a + b - k + 1 = p + a + b + 1 - k by ring,
    show (n : ℤ) + (a - 1) + b - k + 1 = n + a + b - k by ring, show (n : ℤ) + a + b - k + 1 = n + a + b + 1 - k by ring]
  ring

theorem racG_eq : racG v n p a b k = racKappa v (v ^ n) (v ^ p) (v ^ a) (v ^ b)
    * racQ v (v ^ n) (v ^ p) (v ^ a) (v ^ b) (v ^ k) / (v ^ k) ^ 2
    * qn v ((k : ℤ) - (n + a) + 1) * qn v ((k : ℤ) - (p + a) + 1) * qn v ((k : ℤ) - (p + b)) * qn v ((k : ℤ) - (n + b))
    * racE v n p a b k := by
  unfold racG racE
  rw [rf_shift hg ((k : ℤ) - (n + a)) (by omega), rf_shift hg ((k : ℤ) - (p + a)) (by omega),
    rf_shift hg ((k : ℤ) - (p + b) - 1) (by omega), rf_shift hg ((k : ℤ) - (n + b) - 1) (by omega)]
  rw [show (k : ℤ) - (p + b) - 1 + 1 = k - (p + b) by ring, show (k : ℤ) - (n + b) - 1 + 1 = k - (n + b) by ring]
  ring

theorem racG_succ_eq : racG v n p a b (k + 1) = -(racKappa v (v ^ n) (v ^ p) (v ^ a) (v ^ b)
    * racQ v (v ^ n) (v ^ p) (v ^ a) (v ^ b) (v * v ^ k) / (v * v ^ k) ^ 2)
    * qn v ((k : ℤ) + 2) * qn v ((p : ℤ) + a + b + 1 - k) * qn v ((n : ℤ) + a + b + 1 - k) * qn v ((n : ℤ) + p - k)
    * racE v n p a b k := by
  unfold racG racE
  rw [pow_succ, mul_comm (v ^ k) v, qfac_succ]
  push_cast
  rw [rf_shift hg ((p : ℤ) + a + b + 1 - (k + 1)) (by omega), rf_shift hg ((n : ℤ) + a + b + 1 - (k + 1)) (by omega),
    rf_shift hg ((n : ℤ) + p - (k + 1)) (by omega)]
  rw [show (k : ℤ) + 1 - (n + a) = k - (n + a) + 1 by ring, show (k : ℤ) + 1 - (p + a) = k - (p + a) + 1 by ring,
    show (k : ℤ) + 1 - (p + b) - 1 = k - (p + b) by ring, show (k : ℤ) + 1 - (n + b) - 1 = k - (n + b) by ring,
    show (p : ℤ) + a + b + 1 - (k + 1) + 1 = p + a + b + 1 - k by ring,
    show (n : ℤ) + a + b + 1 - (k + 1) + 1 = n + a + b + 1 - k by ring,
    show (n : ℤ) + p - (k + 1) + 1 = n + p - k by ring, show (k : ℤ) + 1 + 1 = k + 2 by ring]
  ring

end Decomp

/-! ### Nonvanishing of the coefficients' denominators, from genericity -/

theorem qn_mono (m : ℤ) (z : K) (hz : v ^ m = z) : qn v m = Q v z := by rw [qn_eq_Q, hz]

theorem Q_pow_eq (m : ℕ) : Q v (v ^ m) = qn v m := by rw [qn_eq_Q, zpow_natCast]

/-- `racWd` factored, so that its nonvanishing is the nonvanishing of `[1], [a], [2a], [2a+1], [2a+2]`. -/
theorem racWd_factor (N P Va Vb : K) : racWd v N P Va Vb
    = -((Va ^ 2 - 1) * (Va ^ 2 + 1) * ((v * Va ^ 2) ^ 2 - 1) * (v ^ 2 * Va ^ 2 + 1) * v * (v ^ 2 - 1) ^ 2
        * P ^ 3 * N ^ 3 * Vb ^ 4) := by
  unfold racWd; ring

section Generic

variable (hv : v ≠ 0)
include hv

/-- `[m] ≠ 0` says `(v^m)² ≠ 1`. -/
theorem sq_sub_one_ne {m : ℕ} (h : qn v m ≠ 0) : (v ^ m) ^ 2 - 1 ≠ 0 := by
  intro h1; apply h
  unfold qn
  rw [zpow_natCast, zpow_neg, zpow_natCast]
  have : v ^ m - (v ^ m)⁻¹ = 0 := by
    have hm : v ^ m ≠ 0 := pow_ne_zero _ hv
    field_simp; linear_combination h1
  rw [this, zero_div]

theorem racWd_ne {L : ℕ} (hg : Generic v L) {n p a b : ℕ} (ha : 1 ≤ a) (hL : 2 * a + 2 ≤ L) :
    racWd v (v ^ n) (v ^ p) (v ^ a) (v ^ b) ≠ 0 := by
  rw [racWd_factor]
  have h1 : (v ^ 1) ^ 2 - 1 ≠ 0 := sq_sub_one_ne hv (hg 1 le_rfl (by omega))
  have ha' : (v ^ a) ^ 2 - 1 ≠ 0 := sq_sub_one_ne hv (hg a ha (by omega))
  have h2a : (v ^ (2 * a)) ^ 2 - 1 ≠ 0 := sq_sub_one_ne hv (hg (2 * a) (by omega) (by omega))
  have h2a1 : (v ^ (2 * a + 1)) ^ 2 - 1 ≠ 0 := sq_sub_one_ne hv (hg (2 * a + 1) (by omega) (by omega))
  have h2a2 : (v ^ (2 * a + 2)) ^ 2 - 1 ≠ 0 := sq_sub_one_ne hv (hg (2 * a + 2) (by omega) (by omega))
  have e2a : (v ^ (2 * a)) ^ 2 - 1 = ((v ^ a) ^ 2 - 1) * ((v ^ a) ^ 2 + 1) := by ring
  have e2a1 : (v ^ (2 * a + 1)) ^ 2 - 1 = (v * (v ^ a) ^ 2) ^ 2 - 1 := by ring
  have e2a2 : (v ^ (2 * a + 2)) ^ 2 - 1 = (v ^ 2 * (v ^ a) ^ 2 - 1) * (v ^ 2 * (v ^ a) ^ 2 + 1) := by ring
  rw [e2a] at h2a; rw [e2a1] at h2a1; rw [e2a2] at h2a2
  have hp1 : (v ^ a) ^ 2 + 1 ≠ 0 := (mul_ne_zero_iff.1 h2a).2
  have hp2 : v ^ 2 * (v ^ a) ^ 2 + 1 ≠ 0 := (mul_ne_zero_iff.1 h2a2).2
  have hv2 : v ^ 2 - 1 ≠ 0 := by rw [pow_one] at h1; exact h1
  refine neg_ne_zero.2 ?_
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero ha' hp1) h2a1) hp2) hv) (pow_ne_zero _ hv2)) (pow_ne_zero _ (pow_ne_zero _ hv))) (pow_ne_zero _ (pow_ne_zero _ hv))) (pow_ne_zero _ (pow_ne_zero _ hv))

omit hv in
theorem Q_two_a_ne {L : ℕ} (hg : Generic v L) {a : ℕ} (hL : 2 * a ≤ L) (ha : 1 ≤ a) : Q v ((v ^ a) ^ 2) ≠ 0 := by
  rw [← pow_mul, Q_pow_eq]; exact hg (a * 2) (by omega) (by omega)

omit hv in
theorem Q_two_a_one_ne {L : ℕ} (hg : Generic v L) {a : ℕ} (hL : 2 * a + 1 ≤ L) : Q v (v * (v ^ a) ^ 2) ≠ 0 := by
  rw [show v * (v ^ a) ^ 2 = v ^ (2 * a + 1) by ring, Q_pow_eq]; exact hg (2 * a + 1) (by omega) hL

omit hv in
theorem Q_two_a_two_ne {L : ℕ} (hg : Generic v L) {a : ℕ} (hL : 2 * a + 2 ≤ L) : Q v (v ^ 2 * (v ^ a) ^ 2) ≠ 0 := by
  rw [show v ^ 2 * (v ^ a) ^ 2 = v ^ (2 * a + 2) by ring, Q_pow_eq]; exact hg (2 * a + 2) (by omega) hL

theorem brace_a_ne {L : ℕ} (hg : Generic v L) {a : ℕ} (hL : 2 * a ≤ L) (ha : 1 ≤ a) : v ^ a + (v ^ a)⁻¹ ≠ 0 := by
  have h2a := sq_sub_one_ne hv (hg (2 * a) (by omega) hL)
  have e : (v ^ (2 * a)) ^ 2 - 1 = ((v ^ a) ^ 2 - 1) * ((v ^ a) ^ 2 + 1) := by ring
  rw [e] at h2a
  have hp := (mul_ne_zero_iff.1 h2a).2
  have hva : v ^ a ≠ 0 := pow_ne_zero _ hv
  intro h; apply hp
  have : v ^ a * (v ^ a + (v ^ a)⁻¹) = (v ^ a) ^ 2 + 1 := by field_simp
  rw [← this, h, mul_zero]

theorem brace_a_one_ne {L : ℕ} (hg : Generic v L) {a : ℕ} (hL : 2 * a + 2 ≤ L) :
    v * v ^ a + (v * v ^ a)⁻¹ ≠ 0 := by
  have h2a2 := sq_sub_one_ne hv (hg (2 * a + 2) (by omega) hL)
  have e : (v ^ (2 * a + 2)) ^ 2 - 1 = ((v * v ^ a) ^ 2 - 1) * ((v * v ^ a) ^ 2 + 1) := by ring
  rw [e] at h2a2
  have hp := (mul_ne_zero_iff.1 h2a2).2
  have hva : v * v ^ a ≠ 0 := mul_ne_zero hv (pow_ne_zero _ hv)
  intro h; apply hp
  have : v * v ^ a * (v * v ^ a + (v * v ^ a)⁻¹) = (v * v ^ a) ^ 2 + 1 := by field_simp
  rw [← this, h, mul_zero]

end Generic

/-! ### The pointwise step and the telescoped recurrence -/

/-- **The WZ-type step**: `x F(a) - α' F(a+1) - β' F(a) - γ' F(a-1) = G(k+1) - G(k)`, for `a ≥ 1`. -/
theorem rac_step (hv : v ≠ 0) (hg : Generic v L) {n p a b k : ℕ} (ha : 1 ≤ a)
    (hL : 2 * n + 2 * p + 2 * a + b + k + 4 ≤ L) :
    racX v (v ^ b) * racF v n p a b k - racAl v (v ^ n) (v ^ p) (v ^ a) * racF v n p (a + 1) b k
      - racBe v (v ^ n) (v ^ p) (v ^ a) * racF v n p a b k - racGa v (v ^ n) (v ^ p) (v ^ a) * racF v n p (a - 1) b k
    = racG v n p a b (k + 1) - racG v n p a b k := by
  have hd : v - v⁻¹ ≠ 0 := by
    have := hg 1 le_rfl (by omega); intro h0; apply this; simp [qn, h0]
  have hL' : 2 * n + 2 * p + a + b + k + 4 ≤ L := by omega
  rw [racF_eq hg hL', racF_succ_eq hg hL', racF_pred_eq hg hL' ha, racG_succ_eq hg hL', racG_eq hg hL']
  set X : K := v ^ k
  set N : K := v ^ n
  set P : K := v ^ p
  set Va : K := v ^ a
  set Vb : K := v ^ b
  have hX : X ≠ 0 := pow_ne_zero _ hv
  have hN : N ≠ 0 := pow_ne_zero _ hv
  have hP : P ≠ 0 := pow_ne_zero _ hv
  have hVa : Va ≠ 0 := pow_ne_zero _ hv
  have hVb : Vb ≠ 0 := pow_ne_zero _ hv
  have zk : v ^ (k : ℤ) = X := zpow_natCast v k
  have zn : v ^ (n : ℤ) = N := zpow_natCast v n
  have zp : v ^ (p : ℤ) = P := zpow_natCast v p
  have za : v ^ (a : ℤ) = Va := zpow_natCast v a
  have zb : v ^ (b : ℤ) = Vb := zpow_natCast v b
  -- the q-integers of the five terms, as `Q` of monomials in the atoms
  have q1 : qn v ((k : ℤ) - (n + a) + 1) = Q v (v * X / (N * Va)) :=
    qn_mono _ _ (by rw [zpow_add₀ hv, zpow_sub₀ hv, zpow_add₀ hv, zk, zn, za, zpow_one]; ring)
  have q2 : qn v ((k : ℤ) - (p + a) + 1) = Q v (v * X / (P * Va)) :=
    qn_mono _ _ (by rw [zpow_add₀ hv, zpow_sub₀ hv, zpow_add₀ hv, zk, zp, za, zpow_one]; ring)
  have q3 : qn v ((p : ℤ) + a + b + 1 - k) = Q v (v * (P * Va * Vb) / X) :=
    qn_mono _ _ (by rw [zpow_sub₀ hv, zpow_add₀ hv, zpow_add₀ hv, zpow_add₀ hv, zk, zp, za, zb, zpow_one]; ring)
  have q4 : qn v ((n : ℤ) + a + b + 1 - k) = Q v (v * (N * Va * Vb) / X) :=
    qn_mono _ _ (by rw [zpow_sub₀ hv, zpow_add₀ hv, zpow_add₀ hv, zpow_add₀ hv, zk, zn, za, zb, zpow_one]; ring)
  have q5 : qn v ((k : ℤ) - (n + a)) = Q v (X / (N * Va)) :=
    qn_mono _ _ (by rw [zpow_sub₀ hv, zpow_add₀ hv, zk, zn, za])
  have q6 : qn v ((k : ℤ) - (p + a)) = Q v (X / (P * Va)) :=
    qn_mono _ _ (by rw [zpow_sub₀ hv, zpow_add₀ hv, zk, zp, za])
  have q7 : qn v ((p : ℤ) + a + b - k) = Q v ((P * Va * Vb) / X) :=
    qn_mono _ _ (by rw [zpow_sub₀ hv, zpow_add₀ hv, zpow_add₀ hv, zk, zp, za, zb])
  have q8 : qn v ((n : ℤ) + a + b - k) = Q v ((N * Va * Vb) / X) :=
    qn_mono _ _ (by rw [zpow_sub₀ hv, zpow_add₀ hv, zpow_add₀ hv, zk, zn, za, zb])
  have q9 : qn v ((k : ℤ) - (p + b)) = Q v (X / (P * Vb)) :=
    qn_mono _ _ (by rw [zpow_sub₀ hv, zpow_add₀ hv, zk, zp, zb])
  have q10 : qn v ((k : ℤ) - (n + b)) = Q v (X / (N * Vb)) :=
    qn_mono _ _ (by rw [zpow_sub₀ hv, zpow_add₀ hv, zk, zn, zb])
  have q11 : qn v ((k : ℤ) + 2) = Q v (v ^ 2 * X) :=
    qn_mono _ _ (by rw [zpow_add₀ hv, zk, zpow_ofNat]; ring)
  have q12 : qn v ((n : ℤ) + p - k) = Q v ((N * P) / X) :=
    qn_mono _ _ (by rw [zpow_sub₀ hv, zpow_add₀ hv, zk, zn, zp])
  rw [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12]
  have key := racah_scalar v N P Va Vb X hv hN hP hVa hVb hX hd (racWd_ne hv hg ha (by omega))
    (Q_two_a_ne hg (by omega) ha) (Q_two_a_one_ne hg (by omega)) (Q_two_a_two_ne hg (by omega))
    (brace_a_ne hv hg (by omega) ha) (brace_a_one_ne hv hg (by omega))
  unfold racT1 racT2 racT3 racT4 racT5 at key
  linear_combination racE v n p a b k * key

theorem racG_zero {n p a b : ℕ} (ha : 1 ≤ a) : racG v n p a b 0 = 0 := by
  unfold racG; rw [rf_of_neg v (show ((0 : ℕ) : ℤ) - (n + a) < 0 by omega)]; ring

theorem racG_top {n p a b : ℕ} : racG v n p a b (n + p + 1) = 0 := by
  unfold racG; rw [rf_of_neg v (show (n : ℤ) + p - ((n + p + 1 : ℕ) : ℤ) < 0 by push_cast; omega)]; ring

/-- **The three-term recurrence of Racah's sum**, for `a ≥ 1`. -/
theorem racah_rec (hv : v ≠ 0) (hg : Generic v L) {n p a b : ℕ} (ha : 1 ≤ a)
    (hL : 3 * n + 3 * p + 2 * a + b + 4 ≤ L) :
    racX v (v ^ b) * racS v n p a b = racAl v (v ^ n) (v ^ p) (v ^ a) * racS v n p (a + 1) b
      + racBe v (v ^ n) (v ^ p) (v ^ a) * racS v n p a b + racGa v (v ^ n) (v ^ p) (v ^ a) * racS v n p (a - 1) b := by
  have h : ∑ k ∈ Finset.range (n + p + 1), (racG v n p a b (k + 1) - racG v n p a b k) = 0 := by
    rw [Finset.sum_range_sub (fun k => racG v n p a b k), racG_top, racG_zero ha, sub_zero]
  have h2 : ∑ k ∈ Finset.range (n + p + 1), (racX v (v ^ b) * racF v n p a b k
      - racAl v (v ^ n) (v ^ p) (v ^ a) * racF v n p (a + 1) b k - racBe v (v ^ n) (v ^ p) (v ^ a) * racF v n p a b k
      - racGa v (v ^ n) (v ^ p) (v ^ a) * racF v n p (a - 1) b k) = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact rac_step hv hg ha (by rw [Finset.mem_range] at hk; omega)
  unfold racS
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  linear_combination h2

/-! ### Below the first admissible row, and the `a = 0` row -/

/-- Below the first admissible row every term vanishes: with `n = p + a + 1` the slots satisfy `B1 = A4 - 1`. -/
theorem racF_below_left {n p a b k : ℕ} (h : n = p + a + 1) : racF v n p a b k = 0 := by
  unfold racF
  rcases le_or_gt ((n : ℤ) + b) k with hk | hk
  · rw [rf_of_neg v (show (p : ℤ) + a + b - k < 0 by omega)]; ring
  · rw [rf_of_neg v (show (k : ℤ) - (n + b) < 0 by omega)]; ring

theorem racF_below_right {n p a b k : ℕ} (h : p = n + a + 1) : racF v n p a b k = 0 := by
  unfold racF
  rcases le_or_gt ((p : ℤ) + b) k with hk | hk
  · rw [rf_of_neg v (show (n : ℤ) + a + b - k < 0 by omega)]; ring
  · rw [rf_of_neg v (show (k : ℤ) - (p + b) < 0 by omega)]; ring

theorem racS_below {n p a b : ℕ} (h : n = p + a + 1 ∨ p = n + a + 1) : racS v n p a b = 0 := by
  unfold racS
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases h with h | h
  · exact racF_below_left h
  · exact racF_below_right h

/-- At `a = 0` (`n = p`) the only surviving term is `k = n + b`. -/
theorem racF_a0_support {n b k : ℕ} (hk : k ≠ n + b) : racF v n n 0 b k = 0 := by
  unfold racF
  simp only [Nat.cast_zero, add_zero]
  rcases lt_or_gt_of_ne hk with hk | hk
  · rw [rf_of_neg v (show (k : ℤ) - (n + b) < 0 by omega)]; ring
  · rw [rf_of_neg v (show (n : ℤ) + b - k < 0 by omega)]; ring

/-- At `a = 1` (`n = p`) the surviving terms are `k = n + b` and `k = n + b + 1`. -/
theorem racF_a1_support {n b k : ℕ} (hk : k ≠ n + b) (hk' : k ≠ n + b + 1) : racF v n n 1 b k = 0 := by
  unfold racF
  simp only [Nat.cast_one]
  rcases lt_or_gt_of_ne hk with hk | hk
  · rw [rf_of_neg v (show (k : ℤ) - (n + b) < 0 by omega)]; ring
  · rw [rf_of_neg v (show (n : ℤ) + 1 + b - k < 0 by omega)]; ring

/-- The `a = 0` relation as a rational identity: with `X = v^b`, `N = v^n`,
`x(b) = (d² / [2]) ([b]² - [n+b+2][n-b]) + {n+1}² / {1}`. -/
theorem a0_scalar (v N X : K) (hv : v ≠ 0) (hN : N ≠ 0) (hX : X ≠ 0) (hd : v - v⁻¹ ≠ 0)
    (h2 : Q v (v ^ 2) ≠ 0) (h1 : v + v⁻¹ ≠ 0) :
    v * X ^ 2 + (v * X ^ 2)⁻¹
      = (v - v⁻¹) ^ 2 / Q v (v ^ 2) * (Q v X ^ 2 - Q v (v ^ 2 * N * X) * Q v (N / X))
        + (v * N + (v * N)⁻¹) ^ 2 / (v + v⁻¹) := by
  have hd' : v ^ 2 - 1 ≠ 0 := by intro h; apply hd; field_simp; linear_combination h
  have h2' : v ^ 4 - 1 ≠ 0 := by intro h; apply h2; unfold Q; field_simp; linear_combination h
  have h1' : v ^ 2 + 1 ≠ 0 := by intro h; apply h1; field_simp; linear_combination h
  unfold Q at *
  field_simp
  ring

/-! ### The `a = 0` row (`n = p`): a one-term and a two-term sum -/

theorem rf_one (hd : v - v⁻¹ ≠ 0) : rf v 1 = 1 := by
  have h1 : qn v 1 = 1 := by unfold qn; simp [div_self hd]
  rw [rf_of_nonneg v (by norm_num)]
  show (qfac v 1)⁻¹ = 1
  simp only [qfac_succ, qfac_zero, one_mul, Nat.cast_zero, zero_add, h1, inv_one]

/-- `S(0, b) = F(0, b, n + b)`. -/
theorem racS_a0 {n b : ℕ} (hb : b ≤ n) : racS v n n 0 b = racF v n n 0 b (n + b) := by
  unfold racS
  rw [Finset.sum_eq_single (n + b)]
  · intro k _ hk; exact racF_a0_support hk
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- `S(1, b) = F(1, b, n + b) + F(1, b, n + b + 1)` (the second term vanishes when `b = n`). -/
theorem racS_a1 {n b : ℕ} (hb : b ≤ n) : racS v n n 1 b = racF v n n 1 b (n + b) + racF v n n 1 b (n + b + 1) := by
  unfold racS
  have hext : ∑ k ∈ Finset.range (n + n + 1), racF v n n 1 b k = ∑ k ∈ Finset.range (n + n + 2), racF v n n 1 b k := by
    rw [Finset.sum_range_succ _ (n + n + 1)]
    have : racF v n n 1 b (n + n + 1) = 0 := by
      unfold racF; rw [rf_of_neg v (show (n : ℤ) + n - ((n + n + 1 : ℕ) : ℤ) < 0 by push_cast; omega)]; ring
    rw [this, add_zero]
  rw [hext, Finset.sum_eq_add_of_mem (n + b) (n + b + 1) (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega))
    (by omega)]
  intro k _ hk
  exact racF_a1_support hk.1 hk.2

/-- The coefficients of the `a = 0` row: `α₀ = (v - v⁻¹)² / [2]` and `β₀ = {n+1}² / {1}`.  (`racBe` at `Va = 1`
would carry `{0} = 2` in its denominator, which vanishes in characteristic 2; these do not.) -/
noncomputable def racAl0 (v : K) : K := (v - v⁻¹) ^ 2 / Q v (v ^ 2)
noncomputable def racBe0 (v N : K) : K := (v * N + (v * N)⁻¹) ^ 2 / (v + v⁻¹)

/-- **The `a = 0` relation** (`n = p`): `x S(0) = α₀ S(1) + β₀ S(0)`. -/
theorem racah_rec0 (hv : v ≠ 0) (hg : Generic v L) {n b : ℕ} (hb : b ≤ n) (hL : 2 * n + 3 ≤ L) :
    racX v (v ^ b) * racS v n n 0 b = racAl0 v * racS v n n 1 b + racBe0 v (v ^ n) * racS v n n 0 b := by
  have hd : v - v⁻¹ ≠ 0 := by
    have := hg 1 le_rfl (by omega); intro h0; apply this; simp [qn, h0]
  rw [racS_a0 hb, racS_a1 hb]
  set N : K := v ^ n
  set X : K := v ^ b
  have hN : N ≠ 0 := pow_ne_zero _ hv
  have hX : X ≠ 0 := pow_ne_zero _ hv
  have zn : v ^ (n : ℤ) = N := zpow_natCast v n
  have zb : v ^ (b : ℤ) = X := zpow_natCast v b
  -- the three terms as multiples of `E0 = F(0, b, n + b)`
  set E0 : K := racF v n n 0 b (n + b)
  have hE0 : E0 = (-1) ^ (n + b) * qfac v (n + b + 1) * rf v b * rf v b * rf v ((n : ℤ) - b) := by
    simp only [E0, racF]
    push_cast
    rw [show (n : ℤ) + b - (n + 0) = b by ring, show (n : ℤ) + b - (n + b) = 0 by ring,
      show (n : ℤ) + 0 + b - (n + b) = 0 by ring, show (n : ℤ) + n - (n + b) = n - b by ring]
    simp only [rf_zero]; ring
  have h1 : racF v n n 1 b (n + b) = qn v b ^ 2 * E0 := by
    rw [hE0]; unfold racF; push_cast
    rw [show (n : ℤ) + b - (n + 1) = (b - 1 : ℤ) by ring, show (n : ℤ) + b - (n + b) = 0 by ring,
      show (n : ℤ) + 1 + b - (n + b) = 1 by ring, show (n : ℤ) + n - (n + b) = n - b by ring,
      rf_shift hg ((b : ℤ) - 1) (by omega), show (b : ℤ) - 1 + 1 = b by ring, rf_one hd, rf_zero]
    ring
  have h2 : racF v n n 1 b (n + b + 1) = -(qn v ((n : ℤ) + b + 2) * qn v ((n : ℤ) - b)) * E0 := by
    rw [hE0]; unfold racF; push_cast
    rw [show (n : ℤ) + b + 1 - (n + 1) = b by ring, show (n : ℤ) + b + 1 - (n + b) = 1 by ring,
      show (n : ℤ) + 1 + b - (n + b + 1) = 0 by ring, show (n : ℤ) + n - (n + b + 1) = (n - b - 1 : ℤ) by ring,
      rf_shift hg ((n : ℤ) - b - 1) (by omega), show (n : ℤ) - b - 1 + 1 = n - b by ring, rf_one hd, rf_zero,
      show n + b + 1 + 1 = (n + b + 1) + 1 by ring, qfac_succ, pow_succ]
    push_cast
    rw [show (n : ℤ) + b + 1 + 1 = n + b + 2 by ring]
    ring
  rw [h1, h2]
  have qb : qn v b = Q v X := by rw [qn_eq_Q, zb]
  have qn2 : qn v ((n : ℤ) + b + 2) = Q v (v ^ 2 * N * X) := by
    apply qn_mono
    rw [show (n : ℤ) + b + 2 = n + b + 1 + 1 by ring, zpow_add₀ hv, zpow_add₀ hv, zpow_add₀ hv, zn, zb, zpow_one]
    ring
  have qnb : qn v ((n : ℤ) - b) = Q v (N / X) := qn_mono _ _ (by rw [zpow_sub₀ hv, zn, zb])
  rw [qb, qn2, qnb]
  have h2q : Q v (v ^ 2) ≠ 0 := by rw [Q_pow_eq]; exact hg 2 (by omega) (by omega)
  have h1q : v + v⁻¹ ≠ 0 := by
    have := sq_sub_one_ne hv (hg 2 (by omega) (by omega))
    have e : (v ^ 2) ^ 2 - 1 = (v ^ 2 - 1) * (v ^ 2 + 1) := by ring
    rw [e] at this
    have hp := (mul_ne_zero_iff.1 this).2
    intro h; apply hp
    have : v * (v + v⁻¹) = v ^ 2 + 1 := by field_simp
    rw [← this, h, mul_zero]
  have key := a0_scalar v N X hv hN hX hd h2q h1q
  unfold racX racAl0 racBe0
  linear_combination E0 * key


/-! ### The reduced symmetrisation identities (for the weights of the orthogonality argument) -/

/-- `[2a+1] [p-a] [n-a] [p+a+2] [n+a+2] · α'(a) = [2a+3] [a+1]² [p+a+1-n] [n+a+1-p] · γ'(a+1)`, for `a ≥ 1`. -/
theorem symm_scalar (v N P Va : K) (hv : v ≠ 0) (hN : N ≠ 0) (hP : P ≠ 0) (hVa : Va ≠ 0) (hd : v - v⁻¹ ≠ 0)
    (h1 : Q v (v * Va ^ 2) ≠ 0) (h2 : Q v (v ^ 2 * Va ^ 2) ≠ 0) (h3 : Q v (v ^ 3 * Va ^ 2) ≠ 0) :
    Q v (v * Va ^ 2) * Q v (P / Va) * Q v (N / Va) * Q v (v ^ 2 * P * Va) * Q v (v ^ 2 * N * Va) * racAl v N P Va
      = Q v (v ^ 3 * Va ^ 2) * Q v (v * Va) ^ 2 * Q v (v * Va * P / N) * Q v (v * Va * N / P) * racGa v N P (v * Va) := by
  have hd' : v ^ 2 - 1 ≠ 0 := by intro h; apply hd; field_simp; linear_combination h
  unfold racAl racGa
  rw [show (v * Va) ^ 2 = v ^ 2 * Va ^ 2 by ring, show v * (v ^ 2 * Va ^ 2) = v ^ 3 * Va ^ 2 by ring]
  generalize Q v (v * Va ^ 2) = q1 at h1 ⊢
  generalize Q v (v ^ 2 * Va ^ 2) = q2 at h2 ⊢
  generalize Q v (v ^ 3 * Va ^ 2) = q3 at h3 ⊢
  unfold Q
  field_simp

/-- The same at `a = 0` (`n = p`, `Va = 1`) with `α₀`: `[1] [p] [p] [p+2] [p+2] · α₀ = [3] [1]² [1] [1] · γ'(1)`. -/
theorem symm_scalar0 (v N : K) (hv : v ≠ 0) (hN : N ≠ 0) (hd : v - v⁻¹ ≠ 0)
    (h2 : Q v (v ^ 2) ≠ 0) (h3 : Q v (v ^ 3) ≠ 0) :
    Q v v * Q v N * Q v N * Q v (v ^ 2 * N) * Q v (v ^ 2 * N) * racAl0 v
      = Q v (v ^ 3) * Q v v ^ 2 * Q v v * Q v v * racGa v N N v := by
  have hd' : v ^ 2 - 1 ≠ 0 := by intro h; apply hd; field_simp; linear_combination h
  unfold racAl0 racGa
  rw [show v * N * v = v ^ 2 * N by ring, show v * N / v = N by field_simp, show v * v ^ 2 = v ^ 3 by ring]
  generalize Q v (v ^ 2) = q2 at h2 ⊢
  generalize Q v (v ^ 3) = q3 at h3 ⊢
  unfold Q
  field_simp


end QSeries
end JonesRec

#print axioms JonesRec.QSeries.racah_rec0
#print axioms JonesRec.QSeries.racah_rec
#print axioms JonesRec.QSeries.racS_below
#print axioms JonesRec.QSeries.a0_scalar
#print axioms JonesRec.QSeries.symm_scalar
#print axioms JonesRec.QSeries.symm_scalar0
