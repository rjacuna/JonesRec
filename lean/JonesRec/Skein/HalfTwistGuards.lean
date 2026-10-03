import JonesRec.Skein.EvenChannelTwist
import JonesRec.QSeries.Basic

/-! The coefficient guards in the local half-twist balance follow from the
same bounded q-integer genericity used by the existing source recurrence. -/
namespace JonesRec.Skein
open JonesRec.QSeries
variable {K : Type*} [Field K]

theorem sum_pow_inv_ne (v : K) {L : ℕ} (hg : Generic v L)
    (k : ℕ) (hk : 1 ≤ k) (hL : 2 * k ≤ L) :
    v ^ k + (v ^ k)⁻¹ ≠ 0 := by
  have hq := hg (2 * k) (by omega) hL
  have hn : v ^ (2 * k) - (v ^ (2 * k))⁻¹ ≠ 0 := by
    intro hz
    apply hq
    simp only [qn, zpow_neg, zpow_natCast, hz, zero_div]
  have he : v ^ (2 * k) - (v ^ (2 * k))⁻¹ =
      (v ^ k - (v ^ k)⁻¹) * (v ^ k + (v ^ k)⁻¹) := by
    rw [show 2 * k = k * 2 by omega, pow_mul, ← inv_pow]
    ring
  intro hz
  apply hn
  rw [he, hz, mul_zero]

 theorem racah_halfTwist_denominator_guard (v : K) {L : ℕ} (hg : Generic v L)
    (a : ℕ) (ha : 1 ≤ a) (hL : 2 * (a + 1) ≤ L) :
    (v ^ a + (v ^ a)⁻¹) * (v * v ^ a + (v * v ^ a)⁻¹) ≠ 0 := by
  have he : v * v ^ a = v ^ (a + 1) := by rw [pow_succ]; ring
  rw [he]
  exact mul_ne_zero (sum_pow_inv_ne v hg a ha (by omega))
    (sum_pow_inv_ne v hg (a + 1) (by omega) hL)

#print axioms racah_halfTwist_denominator_guard
end JonesRec.Skein
