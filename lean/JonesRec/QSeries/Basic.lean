import Mathlib

/-!
# q-numbers on ℤ and reciprocal q-factorials

The layer-4a proofs (`lean/certificates/README.md`) manipulate Racah-type sums whose summands are products of
reciprocal q-factorials of integer linear forms.  Writing `rf m = 1 / [m]!` for `m ≥ 0` and `rf m = 0` for `m < 0`
makes every such sum a sum over all of `ℤ` with no bounds: the vanishing does the bookkeeping.  The one rule that
moves between shifted slots is

    rf m = [m + 1] · rf (m + 1)        for every m ∈ ℤ          (`rf_eq_mul_succ`),

which needs only `[m + 1] ≠ 0` when `m ≥ 0` — at `m = -1` both sides vanish because `[0] = 0`.  So a factorial shift
is a multiplication by a q-integer, and a certificate identity becomes a polynomial identity in `v` and the powers
`v ^ b`, `v ^ n`, … — checked by `ring`.

Here `v` plays the role of `A²`: `[m] = (v ^ m - v ^ (-m)) / (v - v⁻¹)`.
-/

namespace JonesRec
namespace QSeries

variable {K : Type*} [Field K] (v : K)

/-- The q-integer `[m] = (v ^ m - v ^ (-m)) / (v - v⁻¹)`, for any `m ∈ ℤ`. -/
noncomputable def qn (m : ℤ) : K := (v ^ m - v ^ (-m)) / (v - v⁻¹)

/-- The q-factorial `[m]! = [1] [2] ⋯ [m]`. -/
noncomputable def qfac : ℕ → K
  | 0 => 1
  | m + 1 => qfac m * qn v (m + 1)

/-- The reciprocal q-factorial on `ℤ`: `1 / [m]!` for `m ≥ 0`, and `0` for `m < 0`. -/
noncomputable def rf (m : ℤ) : K := if m < 0 then 0 else (qfac v m.toNat)⁻¹

@[simp] theorem qn_zero : qn v 0 = 0 := by simp [qn]

theorem qn_neg (m : ℤ) : qn v (-m) = -qn v m := by
  unfold qn; rw [neg_neg, ← neg_div, neg_sub]

@[simp] theorem qfac_zero : qfac v 0 = 1 := rfl

theorem qfac_succ (m : ℕ) : qfac v (m + 1) = qfac v m * qn v (m + 1) := rfl

theorem rf_of_neg {m : ℤ} (hm : m < 0) : rf v m = 0 := by simp [rf, hm]

theorem rf_of_nonneg {m : ℤ} (hm : 0 ≤ m) : rf v m = (qfac v m.toNat)⁻¹ := by
  simp [rf, not_lt.2 hm]

@[simp] theorem rf_zero : rf v 0 = 1 := by simp [rf]

/-- **Genericity up to `L`**: the q-integers `[1], …, [L]` are nonzero — the engine's `order_ok` condition on its
evaluation points (`v ^ (2k) ≠ 1` for `k ≤ L`). -/
def Generic (L : ℕ) : Prop := ∀ k : ℕ, 1 ≤ k → k ≤ L → qn v k ≠ 0

theorem Generic.mono {v : K} {L M : ℕ} (h : Generic v L) (hM : M ≤ L) : Generic v M :=
  fun k h1 h2 => h k h1 (le_trans h2 hM)

theorem qfac_ne_zero {v : K} {L : ℕ} (h : Generic v L) : ∀ m : ℕ, m ≤ L → qfac v m ≠ 0
  | 0, _ => one_ne_zero
  | m + 1, hm => mul_ne_zero (qfac_ne_zero h m (by omega)) (h (m + 1) (by omega) hm)

/-- **The shift rule**: `rf m = [m + 1] · rf (m + 1)` for every `m ∈ ℤ`, as long as `[m + 1] ≠ 0` when `m ≥ 0`. -/
theorem rf_eq_mul_succ (m : ℤ) (h : 0 ≤ m → qn v (m + 1) ≠ 0) : rf v m = qn v (m + 1) * rf v (m + 1) := by
  rcases lt_trichotomy m (-1) with hlt | heq | hgt
  · rw [rf_of_neg v (by omega), rf_of_neg v (by omega), mul_zero]
  · subst heq; norm_num [rf_of_neg v (show (-1 : ℤ) < 0 by norm_num)]
  · have h0 : 0 ≤ m := by omega
    have hq := h h0
    rw [rf_of_nonneg v h0, rf_of_nonneg v (by omega)]
    have ht : (m + 1).toNat = m.toNat + 1 := by omega
    have hm : ((m.toNat : ℕ) : ℤ) + 1 = m + 1 := by omega
    rw [ht, qfac_succ, mul_inv]
    rw [hm, mul_left_comm, mul_inv_cancel₀ hq, mul_one]

/-- The shift rule under genericity: valid whenever `m + 1 ≤ L`. -/
theorem rf_shift {v : K} {L : ℕ} (hg : Generic v L) (m : ℤ) (hm : m + 1 ≤ L) :
    rf v m = qn v (m + 1) * rf v (m + 1) :=
  rf_eq_mul_succ v m fun h0 => by
    have := hg (m + 1).toNat (by omega) (by omega)
    rwa [show ((m + 1).toNat : ℤ) = m + 1 by omega] at this

/-! ### q-integers as functions of powers of `v`

`[m]` at `m = x + c` is `Q (v ^ x * v ^ c)` with `Q z = (z - z⁻¹) / (v - v⁻¹)`; splitting the powers makes the
atoms `v ^ b`, `v ^ n`, … independent variables for `ring`. -/

/-- `Q z = (z - z⁻¹) / (v - v⁻¹)`: the q-integer of a monomial. -/
noncomputable def Q (z : K) : K := (z - z⁻¹) / (v - v⁻¹)

theorem qn_eq_Q (m : ℤ) : qn v m = Q v (v ^ m) := by
  unfold qn Q; rw [zpow_neg]

theorem qn_add (hv : v ≠ 0) (m k : ℤ) : qn v (m + k) = Q v (v ^ m * v ^ k) := by
  rw [qn_eq_Q, zpow_add₀ hv]

end QSeries
end JonesRec

#print axioms JonesRec.QSeries.rf_eq_mul_succ
#print axioms JonesRec.QSeries.rf_shift
