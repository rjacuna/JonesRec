import JonesRec.Skein.K811PhysicalSecondLocal22Polynomial811
import JonesRec.Holonomic.PhysicalSecondLocalAtoms811

namespace JonesRec.Skein.K811PhysicalSecondLocal22Guards811
open JonesRec.Holonomic
open K811PhysicalSecondLocal22Data811 K811PhysicalSecondLocal22Polynomial811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K

/-- Literal leaf denominators and nested divisors are proved before reduction.
The actual finite top is retained in its separate regularized source theorem. -/
theorem original_regular_at (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2 < n) :
    OriginalRegular v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hp := PhysicalSecondLocalAtoms811.regular_at v hv n k2 k3 hk
  have h0 : f0 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f0,PhysicalSecondLocalAtoms811.atom0,sub_eq_add_neg,add_comm,mul_assoc] using hp.a0
  have h1 : f1 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f1,PhysicalSecondLocalAtoms811.atom1,sub_eq_add_neg,add_comm,mul_assoc] using hp.a1
  have h2 : f2 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f2,PhysicalSecondLocalAtoms811.atom2,sub_eq_add_neg,add_comm,mul_assoc] using hp.a2
  have h3 : f3 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f3,PhysicalSecondLocalAtoms811.atom3,sub_eq_add_neg,add_comm,mul_assoc] using hp.a3
  have h4 : f4 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f4,PhysicalSecondLocalAtoms811.atom4,sub_eq_add_neg,add_comm,mul_assoc] using hp.a4
  have h5 : f5 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f5,PhysicalSecondLocalAtoms811.atom5,sub_eq_add_neg,add_comm,mul_assoc] using hp.a5
  have h6 : f6 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f6,PhysicalSecondLocalAtoms811.atom6,sub_eq_add_neg,add_comm,mul_assoc] using hp.a6
  have h7 : f7 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f7,PhysicalSecondLocalAtoms811.atom7,sub_eq_add_neg,add_comm,mul_assoc] using hp.a7
  have h8 : f8 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f8,PhysicalSecondLocalAtoms811.atom8,sub_eq_add_neg,add_comm,mul_assoc] using hp.a8
  constructor
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · rw [factor3]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 h0) (mul_ne_zero (pow_ne_zero 10 h1) (pow_ne_zero 1 h2))) (mul_ne_zero (pow_ne_zero 1 h3) (mul_ne_zero (pow_ne_zero 1 h4) (pow_ne_zero 1 h5))))
  · rw [factor6]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 12 h0) (pow_ne_zero 18 h1)) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor9]
    exact (pow_ne_zero 1 h5)
  · rw [factor16]
    exact (mul_ne_zero (pow_ne_zero 12 h0) (mul_ne_zero (pow_ne_zero 20 h1) (pow_ne_zero 1 h4)))
  · rw [factor19]
    exact (pow_ne_zero 1 h6)
  · rw [factor26]
    exact (mul_ne_zero (pow_ne_zero 12 h0) (mul_ne_zero (pow_ne_zero 22 h1) (pow_ne_zero 1 h4)))
  · rw [factor29]
    exact (pow_ne_zero 2 h6)
  · rw [factor36]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h0) (pow_ne_zero 8 h1)) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor39]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 h0) (pow_ne_zero 10 h1)) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor1]
    exact one_ne_zero
  · rw [factor41]
    exact (mul_ne_zero (pow_ne_zero 1 h7) (pow_ne_zero 2 h1))
  · rw [factor53]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : ((-1:K)/(1:K)) ≠ 0) (pow_ne_zero 4 h0)) (mul_ne_zero (pow_ne_zero 4 h1) (mul_ne_zero (pow_ne_zero 1 h8) (pow_ne_zero 2 h6))))
  · rw [factor62]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : ((-1:K)/(1:K)) ≠ 0) (mul_ne_zero (pow_ne_zero 8 h0) (pow_ne_zero 12 h1))) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor65]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : ((-1:K)/(1:K)) ≠ 0) (mul_ne_zero (pow_ne_zero 10 h0) (pow_ne_zero 14 h1))) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor80]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : ((-1:K)/(1:K)) ≠ 0) (pow_ne_zero 2 h0)) (mul_ne_zero (pow_ne_zero 2 h1) (mul_ne_zero (pow_ne_zero 1 h8) (pow_ne_zero 1 h6))))
  · rw [factor88]
    exact (pow_ne_zero 1 h7)

#print axioms original_regular_at
end JonesRec.Skein.K811PhysicalSecondLocal22Guards811
