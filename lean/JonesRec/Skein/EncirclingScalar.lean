import JonesRec.Engine.Algorithm
import Mathlib.Tactic

/-! The all-color scalar identity needed by a mixed-color Hopf evaluation.
This proves arithmetic only. Identifying the fusion/twist diagram with an
encircling loop remains a geometric theorem, not an assumption hidden here. -/
namespace JonesRec.Skein
variable {K : Type*} [Field K]

/-- Two adjacent fusion channels evaluate to the encircling eigenvalue.
The exponent is arbitrary, so this is not a finite-color check. -/
theorem encircling_numerator (A : K) (hA : A ≠ 0) (p : ℤ) :
    (A ^ (p + 4) - A ^ (-(p + 4))) * A ^ p +
      (A ^ p - A ^ (-p)) * A ^ (-p - 4) =
    (A ^ (p + 2) + A ^ (-(p + 2))) *
      (A ^ (p + 2) - A ^ (-(p + 2))) := by
  simp only [neg_add_rev, sub_eq_add_neg, zpow_add₀ hA, zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- Quantum-integer form of the two-channel encircling scalar identity. -/
theorem encircling_qint (A : K) (hA : A ≠ 0) (n : ℕ) :
    Engine.qint A (n + 2) * A ^ ((2 * n : ℕ) : ℤ) +
      Engine.qint A n * A ^ (-((2 * n : ℕ) : ℤ) - 4) =
    (A ^ (((2 * n : ℕ) : ℤ) + 2) + A ^ (-(((2 * n : ℕ) : ℤ) + 2))) *
      Engine.qint A (n + 1) := by
  unfold Engine.qint
  have h2 : ((2 * (n + 2) : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) + 4 := by omega
  have h1 : ((2 * (n + 1) : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) + 2 := by omega
  rw [h2, h1]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← mul_div_assoc]
  exact congrArg (fun x : K => x / (A ^ (2 : ℤ) - A ^ (-2 : ℤ)))
    (encircling_numerator A hA ((2 * n : ℕ) : ℤ))

/-- Upper channel of a genuine mixed-color crossing. -/
theorem unit_twist_upper (A : K) (n : ℕ) :
    Engine.twist A n 1 (n + 1) true = A ^ (n : ℤ) := by
  have he : (((n + 1) * (n + 1 + 2) : ℕ) : ℤ) -
      ((n * (n + 2) : ℕ) : ℤ) - ((1 * (1 + 2) : ℕ) : ℤ) = 2 * (n : ℤ) := by
    push_cast
    ring
  unfold Engine.twist
  dsimp only
  rw [he]
  simp

/-- Lower channel, written without natural subtraction at color zero. -/
theorem unit_twist_lower (A : K) (n : ℕ) :
    Engine.twist A (n + 1) 1 n true = -A ^ (-(n : ℤ) - 3) := by
  have he : ((n * (n + 2) : ℕ) : ℤ) -
      (((n + 1) * (n + 1 + 2) : ℕ) : ℤ) - ((1 * (1 + 2) : ℕ) : ℤ) =
      2 * (-(n : ℤ) - 3) := by
    push_cast
    ring
  have hs : (n + 1 + 1 - n) / 2 = 1 := by omega
  unfold Engine.twist
  dsimp only
  rw [he, hs]
  simp

/-- The only non-vacuum channel reachable from a vacuum has twist ratio
`-A^4`, uniformly in the common positive boundary color. -/
theorem vacuum_twist_ratio (A : K) (hA : A ≠ 0) (n : ℕ) :
    Engine.twist A (n + 1) (n + 1) 2 true =
      -A ^ (4 : ℤ) * Engine.twist A (n + 1) (n + 1) 0 true := by
  have hs0 : (n + 1 + (n + 1) - 0) / 2 = n + 1 := by omega
  have hs2 : (n + 1 + (n + 1) - 2) / 2 = n := by omega
  have he0 : ((0 * (0 + 2) : ℕ) : ℤ) -
      (((n + 1) * (n + 1 + 2) : ℕ) : ℤ) -
      (((n + 1) * (n + 1 + 2) : ℕ) : ℤ) =
      2 * (-(((n + 1) * (n + 3) : ℕ) : ℤ)) := by push_cast; ring
  have he2 : ((2 * (2 + 2) : ℕ) : ℤ) -
      (((n + 1) * (n + 1 + 2) : ℕ) : ℤ) -
      (((n + 1) * (n + 1 + 2) : ℕ) : ℤ) =
      2 * (4 - (((n + 1) * (n + 3) : ℕ) : ℤ)) := by push_cast; ring
  unfold Engine.twist
  dsimp only
  rw [he0, he2, hs0, hs2, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num), pow_succ]
  simp only [ite_true]
  rw [sub_eq_add_neg, zpow_add₀ hA]
  ring

#print axioms vacuum_twist_ratio
/-- The two physical mixed-color Hopf channels have the meridian scalar.
The color is `n+1`; color zero is the separate trivial-loop case. -/
theorem hopf_channel_scalar (A : K) (hA : A ≠ 0) (n : ℕ) :
    Engine.loop A (n + 2) * (Engine.twist A (n + 1) 1 (n + 2) true) ^ 2 +
      Engine.loop A n * (Engine.twist A (n + 1) 1 n true) ^ 2 =
    -Engine.casimir A (n + 1) * Engine.loop A (n + 1) := by
  have hsq (p : ℤ) : (A ^ p) ^ 2 = A ^ (2 * p) := by
    rw [pow_two, ← zpow_add₀ hA]
    congr 1
    omega
  have hsign : (-1 : K) ^ (n + 2) = (-1 : K) ^ n := by
    rw [pow_add]
    norm_num
  have hup : n + 1 + 1 = n + 2 := by omega
  rw [← hup, unit_twist_upper, unit_twist_lower, neg_sq, hsq, hsq]
  unfold Engine.loop Engine.casimir
  rw [hup, hsign, pow_succ]
  have hu : 2 * ((n + 1 : ℕ) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) := by omega
  have hl : 2 * (-(n : ℤ) - 3) = -((2 * (n + 1) : ℕ) : ℤ) - 4 := by omega
  have hc : ((2 * (n + 1) + 2 : ℕ) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) + 2 := by omega
  rw [hu, hl, hc]
  have hi := encircling_qint A hA (n + 1)
  have hn : n + 1 + 2 = n + 3 := by omega
  have hn' : n + 1 + 1 = n + 2 := by omega
  rw [hn, hn'] at hi
  rw [show n + 2 + 1 = n + 3 by omega]
  linear_combination (-1 : K) ^ n * hi

#print axioms hopf_channel_scalar
#print axioms unit_twist_upper
#print axioms unit_twist_lower
#print axioms encircling_numerator
#print axioms encircling_qint
end JonesRec.Skein
