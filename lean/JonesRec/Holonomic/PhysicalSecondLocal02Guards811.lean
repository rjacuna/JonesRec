import JonesRec.Holonomic.PhysicalSecondLocal02Polynomial811
import JonesRec.Holonomic.PhysicalSecondLocal00Guards811

namespace JonesRec.Holonomic.PhysicalSecondLocal02Guards811
open PhysicalSecondLocal02Data811 PhysicalSecondLocal02Polynomial811
variable {K : Type*} [Field K]

private theorem positive_pow_plus (v : K) [Ore.QGeneric v] (m : ℕ) (hm : 0 < m) :
    v^m+1 ≠ 0 := by
  intro h
  have he : v^m = -1 := by linear_combination h
  have ht : v^(m*2)=1 := by rw [pow_mul,he]; ring
  exact Ore.QGeneric.pow_ne_one (q:=v) (m*2) (by omega) ht

/-- Literal original strict M2 guards and nested divisors, discharged before
any reduction. The actual finite top has a separate regularized source proof. -/
theorem original_regular_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2 < n) :
    OriginalRegular v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have h0 : f0 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by simpa [f0] using pow_ne_zero n hv
  have h1 : f1 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by simpa [f1] using hv
  have h2 : f2 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    have h := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one (q:=v) (2+n) (by omega))
    simpa [f2,pow_add,sub_eq_add_neg,add_comm,mul_comm] using h
  have h3 : f3 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f3,pow_add,add_comm,mul_comm] using positive_pow_plus v (2+n) (by omega)
  have h4 : f4 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    have h := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one (q:=v) (4+n*2+k3*2) (by omega))
    simpa [f4,pow_add,pow_mul,mul_assoc,mul_comm,mul_left_comm,sub_eq_add_neg,add_comm] using h
  have h5 : f5 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    have h := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one (q:=v) (4+n*2+k2*2) (by omega))
    simpa [f5,pow_add,pow_mul,mul_assoc,mul_comm,mul_left_comm,sub_eq_add_neg,add_comm] using h
  have h6 : f6 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    have h := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one (q:=v) (2+k2*2) (by omega))
    simpa [f6,pow_add,pow_mul,sub_eq_add_neg,add_comm] using h
  have h7 : f7 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    simpa [f7] using pow_ne_zero 2 (pow_ne_zero k2 hv)
  have h8 : f8 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
    have h : v^(n*2) ≠ v^(k2*2) := by
      intro he
      have hi := Ore.qpow_injective v he
      omega
    simpa [f8,pow_mul,sub_eq_add_neg,add_comm] using sub_ne_zero.mpr h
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
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h0) (mul_ne_zero (pow_ne_zero 6 h1) (pow_ne_zero 1 h2))) (mul_ne_zero (pow_ne_zero 1 h3) (mul_ne_zero (pow_ne_zero 1 h4) (pow_ne_zero 1 h5))))
  · rw [factor6]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 10 h0) (pow_ne_zero 14 h1)) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor9]
    exact (pow_ne_zero 1 h5)
  · rw [factor16]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 10 h0) (pow_ne_zero 16 h1)) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor19]
    exact (pow_ne_zero 1 h6)
  · rw [factor26]
    exact (mul_ne_zero (pow_ne_zero 10 h0) (mul_ne_zero (pow_ne_zero 18 h1) (pow_ne_zero 1 h4)))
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
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 h0)) (mul_ne_zero (pow_ne_zero 1 h8) (pow_ne_zero 2 h6)))
  · rw [factor62]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 h0) (pow_ne_zero 12 h1)) (mul_ne_zero (pow_ne_zero 1 h2) (mul_ne_zero (pow_ne_zero 1 h3) (pow_ne_zero 1 h4))))
  · rw [factor77]
    exact (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero (pow_ne_zero 1 h8) (pow_ne_zero 1 h6)))
  · rw [factor85]
    exact (pow_ne_zero 1 h7)

#print axioms original_regular_at
end JonesRec.Holonomic.PhysicalSecondLocal02Guards811
