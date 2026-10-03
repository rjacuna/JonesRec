import JonesRec.Skein.HalfTwistBalance
import JonesRec.Skein.HalfTwistNeighbors
import JonesRec.Skein.HalfTwistMatrix
import JonesRec.Skein.HalfTwistGuards

/-! First local polynomial half-twist identity for actual colored TL loops.
Bandwidth, diagonal balance, and neighboring twists are independently proved
from the existing source recurrence and colored crossing formulas. -/
namespace JonesRec.Skein
open JonesRec.QSeries Matrix
variable {K : Type*} [Field K] [DecidableEq K]

theorem casimir_color (A : K) (n : ℕ) :
    Engine.casimir A n = A ^ 2 * (A ^ 2) ^ n + (A ^ 2 * (A ^ 2) ^ n)⁻¹ := by
  have he : A ^ (2 * n + 2) = A ^ 2 * (A ^ 2) ^ n := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, pow_succ]
    ring
  unfold Engine.casimir
  rw [_root_.zpow_neg, zpow_natCast, he]

/-- Actual first local DAG polynomial relation, for every color under explicit
q-Racah coefficient guards. No sampled loop or half-twist identity is assumed. -/
theorem actual_halfTwist_polynomial (A : K) (hA : A ≠ 0) {L : ℕ}
    (hg : Generic (A ^ 2) L) (n : ℕ) (hL : 18 * n + 8 ≤ L)
    (hD0 : A ^ 2 + (A ^ 2)⁻¹ ≠ 0)
    (hD : ∀ i : Fin (Engine.dim n n), 0 < i.val →
      ((A ^ 2) ^ i.val + ((A ^ 2) ^ i.val)⁻¹) *
        (A ^ 2 * (A ^ 2) ^ i.val + (A ^ 2 * (A ^ 2) ^ i.val)⁻¹) ≠ 0) :
    let t := fun i : Fin (Engine.dim n n) =>
      Engine.twist A n n ((Engine.channels n n).get i) true
    let x := fun i : Fin (Engine.dim n n) => -Engine.casimir A ((Engine.channels n n).get i)
    twistConjugate t (twistConjugate t (loopSigma A n)) =
      (A ^ 2)⁻¹ • (twistConjugate t (loopSigma A n) * diagonal x) -
        ((A ^ 2)⁻¹ ^ 2) • loopSigma A n -
        (2 * (A ^ 2)⁻¹ * (-Engine.casimir A n) ^ 2) • (1 : Matrix _ _ K) := by
  dsimp only
  have hi (i : Fin (Engine.dim n n)) : i.val ≤ n := by
    have h := i.isLt; have hd := dim_self n; omega
  have hv : A ^ 2 ≠ 0 := pow_ne_zero _ hA
  apply halfTwist_matrix_of_local
  · intro i
    rw [channels_self]
    exact twist_even_ne A hA n i.val (hi i)
  · exact loopSigma_far A hA hg n hL
  · intro i
    rw [channels_self, Table.casimir_eq_racX, loopSigma_diag A hA hg n hL i,
      casimir_color]
    by_cases hzero : i.val = 0
    · simp only [Table.beC, hzero, if_true, pow_zero]
      have hb := racBe0_halfTwist_balance (A ^ 2) ((A ^ 2) ^ n) hv hD0
      linear_combination -hb
    · simp only [Table.beC, if_neg hzero]
      have hb := racBe_halfTwist_balance (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ i.val)
        hv (pow_ne_zero _ hv) (pow_ne_zero _ hv) (hD i (by omega))
      linear_combination -hb
  · intro i j hnear
    rw [channels_self, channels_self]
    simpa only [zpow_ofNat] using actual_neighbor_quadratic A hA n i.val j.val (hi i) (hi j) hnear

/-- No additional denominator assumptions: bounded q-integer genericity
supplies every interior and endpoint guard. -/
theorem actual_halfTwist_generic (A : K) (hA : A ≠ 0) {L : ℕ}
    (hg : Generic (A ^ 2) L) (n : ℕ) (hL : 18 * n + 8 ≤ L) :
    let t := fun i : Fin (Engine.dim n n) =>
      Engine.twist A n n ((Engine.channels n n).get i) true
    let x := fun i : Fin (Engine.dim n n) => -Engine.casimir A ((Engine.channels n n).get i)
    twistConjugate t (twistConjugate t (loopSigma A n)) =
      (A ^ 2)⁻¹ • (twistConjugate t (loopSigma A n) * diagonal x) -
        ((A ^ 2)⁻¹ ^ 2) • loopSigma A n -
        (2 * (A ^ 2)⁻¹ * (-Engine.casimir A n) ^ 2) • (1 : Matrix _ _ K) := by
  apply actual_halfTwist_polynomial A hA hg n hL
  · simpa only [pow_one] using sum_pow_inv_ne (A ^ 2) hg 1 le_rfl (by omega)
  · intro i hi
    have hib := i.isLt
    have hd := dim_self n
    exact racah_halfTwist_denominator_guard (A ^ 2) hg i.val hi (by omega)

#print axioms actual_halfTwist_generic
#print axioms actual_halfTwist_polynomial
end JonesRec.Skein
