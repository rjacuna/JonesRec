import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Quantum integers, loop values and twist units, for every colour

The engine computes coloured Jones polynomials in the Kauffman variable `A`, and its arithmetic rests on the quantum
integer `[n] = (A ^ (2 * n) - A ^ (-2 * n)) / (A ^ 2 - A ^ (-2))`, the loop value `Δ n = (-1) ^ n * [n + 1]` and the
twist coefficient of a crossing.  `skein/test_identities_exact.py` checks the identities below over `ℚ(A)` for
finitely many colours; what this file adds is the quantifier: the same statements for every `n`, by induction.

Everything lives in `LaurentPolynomial ℤ`, where `T r` is `A ^ r` for `r : ℤ`, so negative powers cost nothing and no
field of fractions is needed.
-/

namespace JonesRec

open LaurentPolynomial

/-- `A ^ r`, the monomial of the Kauffman variable. -/
noncomputable abbrev mono (r : ℤ) : LaurentPolynomial ℤ := T r

theorem mono_mul (r s : ℤ) : mono r * mono s = mono (r + s) := (T_add r s).symm

@[simp] theorem mono_zero : mono 0 = 1 := by simp [mono]

/-- The quantum integer `[n]`, balanced: `A ^ (2 * (n - 1)) + A ^ (2 * (n - 3)) + ⋯ + A ^ (-2 * (n - 1))`.
The engine writes it as the quotient `(A ^ (2 * n) - A ^ (-2 * n)) / (A ^ 2 - A ^ (-2))`; `qint_mul_eq` is the
statement that the two agree, and this form is manifestly a Laurent polynomial. -/
noncomputable def qint (n : ℕ) : LaurentPolynomial ℤ :=
  ∑ k ∈ Finset.range n, mono (2 * (n : ℤ) - 2 - 4 * k)

/-- The loop value of an `n`-coloured strand: the value of the `n`-coloured unknot. -/
noncomputable def loopVal (n : ℕ) : LaurentPolynomial ℤ := (-1) ^ n * qint (n + 1)

@[simp] theorem qint_zero : qint 0 = 0 := by simp [qint]

@[simp] theorem qint_one : qint 1 = 1 := by simp [qint]

theorem qint_two : qint 2 = mono 2 + mono (-2) := by
  simp [qint, Finset.sum_range_succ]

/-- `(A ^ 2 - A ^ (-2)) * [n] = A ^ (2 * n) - A ^ (-2 * n)`: the balanced sum really is the engine's quotient.
A telescoping sum, so it holds for every `n`. -/
theorem qint_mul_eq (n : ℕ) :
    (mono 2 - mono (-2)) * qint n = mono (2 * n) - mono (-(2 * n)) := by
  set f : ℕ → LaurentPolynomial ℤ := fun k => mono (2 * (n : ℤ) - 4 * k) with hf
  have step : ∀ k ∈ Finset.range n,
      (mono 2 - mono (-2)) * mono (2 * (n : ℤ) - 2 - 4 * k) = f k - f (k + 1) := by
    intro k _
    simp only [hf]
    rw [sub_mul, mono_mul, mono_mul]
    push_cast
    ring_nf
  rw [qint, Finset.mul_sum, Finset.sum_congr rfl step, Finset.sum_range_sub' f n]
  simp only [hf]
  push_cast
  ring_nf

/-- The three-term recursion `[n + 2] = (A ^ 2 + A ^ (-2)) * [n + 1] - [n]`, for every `n`.
Proved by peeling the last term off each sum, so the ring needs no cancellation. -/
theorem qint_rec (n : ℕ) :
    qint (n + 2) = (mono 2 + mono (-2)) * qint (n + 1) - qint n := by
  have hA : qint (n + 2) = ∑ k ∈ Finset.range (n + 2), mono (2 * (n : ℤ) + 2 - 4 * k) := by
    rw [qint]; refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring_nf
  have hB : qint (n + 1) = ∑ k ∈ Finset.range (n + 1), mono (2 * (n : ℤ) - 4 * k) := by
    rw [qint]; refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring_nf
  have hmul : (mono 2 + mono (-2)) * qint (n + 1)
      = (∑ k ∈ Finset.range (n + 1), mono (2 * (n : ℤ) + 2 - 4 * k))
        + ∑ k ∈ Finset.range (n + 1), mono (2 * (n : ℤ) - 2 - 4 * k) := by
    rw [hB, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_mul, mono_mul, mono_mul]
    ring_nf
  rw [hA, hmul, qint,
    Finset.sum_range_succ (fun k : ℕ => mono (2 * (n : ℤ) + 2 - 4 * k)) (n + 1),
    Finset.sum_range_succ (fun k : ℕ => mono (2 * (n : ℤ) - 2 - 4 * k)) n]
  have hcast : (2 : ℤ) * (n : ℤ) + 2 - 4 * ((n : ℤ) + 1) = 2 * (n : ℤ) - 2 - 4 * (n : ℤ) := by ring
  push_cast
  rw [hcast]
  ring

@[simp] theorem loopVal_zero : loopVal 0 = 1 := by simp [loopVal]

/-- The loop value in the form the engine uses. -/
theorem loopVal_eq (n : ℕ) : loopVal n = (-1) ^ n * qint (n + 1) := rfl

/-! ### Twist coefficients

A crossing of two `a`- and `b`-coloured strands in fusion channel `c` contributes
`λ = (-1) ^ m * A ^ e` with `m = (a + b - c) / 2` and `e = (c * (c + 2) - a * (a + 2) - b * (b + 2)) / 2`, and the
opposite crossing contributes `λ` with `e` negated.  Whatever the labels, the two are inverse -- which is what makes
the framing factor a unit, and is checked numerically for finitely many labels in the test suite. -/

/-- A twist coefficient. `sgn` carries `(-1) ^ m` and `e` the exponent. -/
noncomputable def twist (m : ℕ) (e : ℤ) : LaurentPolynomial ℤ := (-1) ^ m * mono e

theorem twist_mul_inv (m : ℕ) (e : ℤ) : twist m e * twist m (-e) = 1 := by
  have h : ((-1 : LaurentPolynomial ℤ)) ^ m * (-1) ^ m = 1 := by
    rw [← mul_pow]; simp
  calc twist m e * twist m (-e)
      = ((-1) ^ m * (-1) ^ m) * (mono e * mono (-e)) := by unfold twist; ring
    _ = 1 := by rw [h, mono_mul]; simp

/-- The kink factor of an `n`-coloured strand, `(-1) ^ n * A ^ (n * (n + 2))`, is the inverse of the twist in the
trivial channel -- so the writhe normalisation and the stabilisation move cancel exactly, for every colour. -/
theorem kink_eq_twist_inv (n : ℕ) :
    twist n (-((n : ℤ) * (n + 2))) * ((-1) ^ n * mono ((n : ℤ) * (n + 2))) = 1 := by
  have := twist_mul_inv n (-((n : ℤ) * (n + 2)))
  simpa [twist] using this

end JonesRec

-- Nothing above rests on `sorry`: each of these prints only Lean's three standard axioms.
#print axioms JonesRec.qint_one
#print axioms JonesRec.qint_two
#print axioms JonesRec.qint_mul_eq
#print axioms JonesRec.qint_rec
#print axioms JonesRec.twist_mul_inv
#print axioms JonesRec.kink_eq_twist_inv
