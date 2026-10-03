import JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
import JonesRec.Holonomic.PhysicalSecondLocalAtoms811

namespace JonesRec.Skein.K811PhysicalSecondLocal30Guards811
open JonesRec.Holonomic
open K811PhysicalSecondLocal30Data811 K811PhysicalSecondLocal30Polynomial811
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
    simpa [f7,PhysicalSecondLocalAtoms811.atom11,sub_eq_add_neg,add_comm,mul_assoc] using hp.a11
  have h8 : f8 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f8,PhysicalSecondLocalAtoms811.atom12,sub_eq_add_neg,add_comm,mul_assoc] using hp.a12
  have h9 : f9 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f9,PhysicalSecondLocalAtoms811.atom9,sub_eq_add_neg,add_comm,mul_assoc] using hp.a9
  have h10 : f10 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f10,PhysicalSecondLocalAtoms811.atom7,sub_eq_add_neg,add_comm,mul_assoc] using hp.a7
  have h11 : f11 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f11,PhysicalSecondLocalAtoms811.atom13,sub_eq_add_neg,add_comm,mul_assoc] using hp.a13
  have h12 : f12 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f12,PhysicalSecondLocalAtoms811.atom14,sub_eq_add_neg,add_comm,mul_assoc] using hp.a14
  have h13 : f13 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f13,PhysicalSecondLocalAtoms811.atom8,sub_eq_add_neg,add_comm,mul_assoc] using hp.a8
  have h14 : f14 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f14,PhysicalSecondLocalAtoms811.atom10,sub_eq_add_neg,add_comm,mul_assoc] using hp.a10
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
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · rw [factor3]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h0) (mul_ne_zero (pow_ne_zero 6 h1) (pow_ne_zero 1 h2))) (mul_ne_zero (pow_ne_zero 1 h3) (mul_ne_zero (pow_ne_zero 1 h4) (pow_ne_zero 1 h5))))
  · rw [factor6]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 10 h0) (pow_ne_zero 14 h1)) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor9]
    exact (pow_ne_zero 1 h5)
  · rw [factor16]
    exact (mul_ne_zero (pow_ne_zero 8 h0) (mul_ne_zero (pow_ne_zero 14 h1) (pow_ne_zero 1 h4)))
  · rw [factor19]
    exact (pow_ne_zero 2 h6)
  · rw [factor26]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h0) (pow_ne_zero 8 h1)) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor29]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 h0) (pow_ne_zero 10 h1)) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor1]
    exact one_ne_zero
  · rw [factor31]
    exact (mul_ne_zero (pow_ne_zero 1 h10) (pow_ne_zero 2 h1))
  · rw [factor44]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : ((-1:K)/(1:K)) ≠ 0) (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 1 h13))) (mul_ne_zero (pow_ne_zero 2 h6) (mul_ne_zero (pow_ne_zero 2 h7) (pow_ne_zero 2 h8))))
  · rw [factor53]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h0) (mul_ne_zero (pow_ne_zero 8 h1) (pow_ne_zero 1 h2))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h7)) (mul_ne_zero (pow_ne_zero 1 h8) (pow_ne_zero 1 h4))))
  · rw [factor56]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 h0) (mul_ne_zero (pow_ne_zero 10 h1) (pow_ne_zero 1 h2))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h7)) (mul_ne_zero (pow_ne_zero 1 h8) (pow_ne_zero 1 h4))))
  · rw [factor69]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : ((-1:K)/(1:K)) ≠ 0) (pow_ne_zero 1 h13)) (mul_ne_zero (pow_ne_zero 2 h6) (mul_ne_zero (pow_ne_zero 1 h7) (pow_ne_zero 1 h8))))
  · rw [factor78]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : ((-1:K)/(1:K)) ≠ 0) (mul_ne_zero (pow_ne_zero 8 h0) (pow_ne_zero 12 h1))) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor81]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : ((-1:K)/(1:K)) ≠ 0) (mul_ne_zero (pow_ne_zero 10 h0) (pow_ne_zero 14 h1))) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor104]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : ((-1:K)/(1:K)) ≠ 0) (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 6 h1))) (mul_ne_zero (pow_ne_zero 1 h7) (mul_ne_zero (pow_ne_zero 1 h8) (pow_ne_zero 1 h4))))
  · rw [factor107]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : ((-1:K)/(1:K)) ≠ 0) (mul_ne_zero (pow_ne_zero 4 h0) (pow_ne_zero 8 h1))) (mul_ne_zero (pow_ne_zero 1 h7) (mul_ne_zero (pow_ne_zero 1 h8) (pow_ne_zero 1 h4))))
  · rw [factor127]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 h9) (mul_ne_zero (pow_ne_zero 6 h0) (pow_ne_zero 6 h1))) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor130]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 h9) (mul_ne_zero (pow_ne_zero 8 h0) (pow_ne_zero 8 h1))) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor142]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : ((-1:K)/(1:K)) ≠ 0) (pow_ne_zero 1 h14)) (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 h1))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 h13) (pow_ne_zero 2 h6)) (mul_ne_zero (pow_ne_zero 1 h7) (pow_ne_zero 1 h8))))
  · rw [factor151]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : ((-1:K)/(1:K)) ≠ 0) (pow_ne_zero 1 h9)) (mul_ne_zero (pow_ne_zero 4 h0) (mul_ne_zero (pow_ne_zero 4 h1) (pow_ne_zero 1 h11)))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 h12) (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 h3))) (mul_ne_zero (pow_ne_zero 2 h7) (mul_ne_zero (pow_ne_zero 2 h8) (pow_ne_zero 1 h4)))))
  · rw [factor154]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : ((-1:K)/(1:K)) ≠ 0) (pow_ne_zero 1 h9)) (mul_ne_zero (pow_ne_zero 6 h0) (mul_ne_zero (pow_ne_zero 6 h1) (pow_ne_zero 1 h11)))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 h12) (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 h3))) (mul_ne_zero (pow_ne_zero 2 h7) (mul_ne_zero (pow_ne_zero 2 h8) (pow_ne_zero 1 h4)))))
  · rw [factor167]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 h9) (pow_ne_zero 8 h0)) (mul_ne_zero (pow_ne_zero 8 h1) (mul_ne_zero (pow_ne_zero 1 h11) (pow_ne_zero 1 h12)))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 h3)) (mul_ne_zero (pow_ne_zero 2 h7) (mul_ne_zero (pow_ne_zero 2 h8) (pow_ne_zero 1 h4)))))
  · rw [factor181]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 h1)) (mul_ne_zero (pow_ne_zero 1 h13) (pow_ne_zero 2 h6)))
  · rw [factor189]
    exact (pow_ne_zero 1 h10)

#print axioms original_regular_at
end JonesRec.Skein.K811PhysicalSecondLocal30Guards811
