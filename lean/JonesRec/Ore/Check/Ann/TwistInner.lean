import JonesRec.Recon.CoeffP.QBinom

/-! Source identities for the finite Gaussian sum used in the 5_2 pilot.
These theorems do not identify that sum with the plat Jones polynomial. -/
namespace JonesRec.Ore.Check.TwistInner
open JonesRec.Recon.CoeffP
variable {K : Type*} [Field K] (q : K)

theorem upper (n j : ℕ) :
    (q^(n+1)-1)*q^j*gb q n j = (q^(n+1)-q^j)*gb q (n+1) j := by
  cases j with
  | zero => simp
  | succ j =>
    by_cases hj : j ≤ n
    · have r := gb_ratio q n j
      rw [gb_succ_succ]
      have e : n+1 = (j+1)+(n-j) := by omega
      rw [e, pow_add]
      linear_combination q^(j+1) * r
    · rw [gb_eq_zero_of_lt q (by omega : n < j+1),
        gb_eq_zero_of_lt q (by omega : n+1 < j+1)]
      ring

theorem lower (n j : ℕ) :
    (q^(j+1)-1)*q^j*gb q n (j+1) = (q^n-q^j)*gb q n j := by
  by_cases hj : j ≤ n
  · have r := gb_ratio q n j
    have e : n = j+(n-j) := by omega
    have ep : q^n = q^j*q^(n-j) := by conv_lhs => rw [e, pow_add]
    rw [ep]
    linear_combination q^j * r
  · rw [gb_eq_zero_of_lt q (by omega : n < j+1), gb_eq_zero_of_lt q (by omega : n < j)]
    ring

theorem local_algebra (X Y c0 c1 c2 c3 : K)
    (h0 : (Y-1)*X*c0 = (Y-X)*c1)
    (h1 : (q*Y-1)*X*c1 = (q*Y-X)*c2)
    (h2 : (q*X-1)*X*c3 = (q*Y-X)*c2) :
    X^2*(q*Y-1)*(q*(1-Y)*c0+(-1-q+q*Y-q^2*Y^2)*c1+c2) =
      (q*Y)^2*(X^2*(1-q*X)*c3-(1-X)*c2) := by
  linear_combination -q*X*(q*Y-1)*h0 +
    (X*(-1+q*Y-q^2*Y^2)-q*Y)*h1 + (q*Y)^2*X*h2

def term (n j : ℕ) : K := q^(j*(j+1))*gb q n j
def flux (n j : ℕ) : K := q^(j*(j-1))*(1-q^j)*gb q (n+2) j
def inner (n : ℕ) : K := ∑ j ∈ Finset.range (n+1), term q n j

theorem weight (j : ℕ) :
    (q^j)^2*q^(j*(j-1))*(1-q^j) = q^(j*(j+1))*(1-q^j) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [← pow_mul, ← pow_add]
    congr 2
    simp only [Nat.add_sub_cancel]
    ring

theorem local_identity (hq : q ≠ 0) (n j : ℕ) :
    (q^(n+2)-1)*(q*(1-q^(n+1))*term q n j +
      (-1-q+q^(n+2)-q^(2*n+4))*term q (n+1) j + term q (n+2) j) =
    q^(2*n+4)*(flux q n (j+1)-flux q n j) := by
  have h0 := upper q n j
  have h1 := upper q (n+1) j
  have h2 := lower q (n+2) j
  have e : q^(n+2) = q*q^(n+1) := by rw [show n+2 = 1+(n+1) by omega, pow_add, pow_one]
  have e' : q^(j+1) = q*q^j := by rw [pow_succ]; ring
  have e2 : q^(2*n+4) = (q*q^(n+1))^2 := by
    rw [← e, ← pow_mul]; congr 1; omega
  rw [e] at h1 h2
  rw [e'] at h2
  have h := local_algebra q (q^j) (q^(n+1)) (gb q n j) (gb q (n+1) j)
    (gb q (n+2) j) (gb q (n+2) (j+1)) h0 h1 h2
  apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero j hq))
  unfold term flux
  simp only [Nat.add_sub_cancel]
  rw [e, e', e2]
  have w := weight q j
  linear_combination q^(j*(j+1)) * h + (q*q^(n+1))^2 * gb q (n+2) j * w

theorem sum_eq_inner (n b : ℕ) (hb : n+1 ≤ b) :
    (∑ j ∈ Finset.range b, term q n j) = inner q n := by
  unfold inner
  symm
  apply Finset.sum_subset (Finset.range_mono hb)
  intro j hj hj'
  have hn : n < j := by
    simp only [Finset.mem_range] at hj hj'
    omega
  simp [term, gb_eq_zero_of_lt q hn]

/-- The component recurrence is proved from the finite sum, including both endpoints. -/
theorem inner_recurrence (hq : q ≠ 0) (hn : ∀ m : ℕ, 0 < m → q^m ≠ 1) (n : ℕ) :
    q*(1-q^(n+1))*inner q n +
      (-1-q+q^(n+2)-q^(2*n+4))*inner q (n+1) + inner q (n+2) = 0 := by
  have hs : (q^(n+2)-1)*(q*(1-q^(n+1))*inner q n +
      (-1-q+q^(n+2)-q^(2*n+4))*inner q (n+1) + inner q (n+2)) = 0 := by
    calc
      _ = ∑ j ∈ Finset.range (n+3),
          (q^(n+2)-1)*(q*(1-q^(n+1))*term q n j +
          (-1-q+q^(n+2)-q^(2*n+4))*term q (n+1) j + term q (n+2) j) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [sum_eq_inner q n (n+3) (by omega),
          sum_eq_inner q (n+1) (n+3) (by omega),
          sum_eq_inner q (n+2) (n+3) (by omega)]
      _ = q^(2*n+4)*(flux q n (n+3)-flux q n 0) := by
        simp_rw [local_identity q hq]
        rw [← Finset.mul_sum, Finset.sum_range_sub]
      _ = 0 := by simp [flux, gb_eq_zero_of_lt q (by omega : n+2 < n+3)]
  exact (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr (hn (n+2) (by omega)))

#print axioms inner_recurrence
end JonesRec.Ore.Check.TwistInner
