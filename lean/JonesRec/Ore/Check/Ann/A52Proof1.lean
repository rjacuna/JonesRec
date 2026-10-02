import Mathlib
namespace A52Proof1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {K : Type*} [Field K] [CharZero K]
-- Variable order: q, Q, V
def f0 (x0 x1 x2 : K) : K := ((1 : K) * x0)
def f1 (x0 x1 x2 : K) : K := ((1 : K) * x2)
def f2 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1 * x2))
def f3 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^4 * x1 * x2))
def f4 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1 * x2))
def nf0_0 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^2 * x1))
def nf0_1 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1))
def nf0_2 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^3 * x1))
def nf0_3 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^4 * x1))
def nf0_4 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1^2))
def nf0_5 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^4 * x1))
def nf0_6 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1))
def nf0_7 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1^2))
def nf0_8 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^7 * x1^2))
def nf0_9 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^9 * x1^2))
def nf0_10 (x0 x1 x2 : K) : K := ((((((1 : K) * x2 + (1 : K) * x0 * x2) + ((-2 : K) * x0^2 * x2^2 + ((-1 : K) * x0^3 * x2^2 + (-1 : K) * x0^3 * x1))) + (((-1 : K) * x0^3 * x1 * x2^2 + ((2 : K) * x0^4 * x2^3 + (-1 : K) * x0^4 * x1 * x2^2)) + ((1 : K) * x0^5 * x1 * x2 + ((2 : K) * x0^5 * x1 * x2^3 + (-1 : K) * x0^6 * x2^4)))) + ((((1 : K) * x0^6 * x1 * x2 + ((1 : K) * x0^6 * x1 * x2^3 + (1 : K) * x0^6 * x1^2 * x2)) + ((-2 : K) * x0^7 * x1 * x2^2 + ((-2 : K) * x0^7 * x1 * x2^4 + (1 : K) * x0^7 * x1^2 * x2))) + (((-2 : K) * x0^8 * x1^2 * x2^2 + ((1 : K) * x0^9 * x1 * x2^3 + (1 : K) * x0^9 * x1 * x2^5)) + ((-1 : K) * x0^9 * x1^2 * x2^2 + ((2 : K) * x0^10 * x1^2 * x2^3 + (-1 : K) * x0^12 * x1^2 * x2^4))))))
def n0 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (nf0_0 x0 x1 x2) ^ 1 * (nf0_1 x0 x1 x2) ^ 1 * (nf0_2 x0 x1 x2) ^ 1 * (nf0_3 x0 x1 x2) ^ 1 * (nf0_4 x0 x1 x2) ^ 1 * (nf0_5 x0 x1 x2) ^ 1 * (nf0_6 x0 x1 x2) ^ 1 * (nf0_7 x0 x1 x2) ^ 1 * (nf0_8 x0 x1 x2) ^ 1 * (nf0_9 x0 x1 x2) ^ 1 * (nf0_10 x0 x1 x2) ^ 1
def d0 (x0 x1 x2 : K) : K := ((-1 : K) / 1) * (f0 x0 x1 x2) ^ 1 * (f1 x0 x1 x2) ^ 2 * (f2 x0 x1 x2) ^ 1 * (f3 x0 x1 x2) ^ 1 * (f4 x0 x1 x2) ^ 1
def m0 (x0 x1 x2 : K) : K := ((-1 : K) / 1)
def c0 (x0 x1 x2 : K) : K := n0 x0 x1 x2 * m0 x0 x1 x2
def nf1_0 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^2 * x2))
def nf1_1 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^2 * x1))
def nf1_2 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^3 * x1))
def nf1_3 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1))
def nf1_4 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^3 * x1))
def nf1_5 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^4 * x1))
def nf1_6 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1^2))
def nf1_7 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^4 * x1))
def nf1_8 (x0 x1 x2 : K) : K := ((((1 : K) + (1 : K) * x0) + ((-1 : K) * x0^2 * x2 + (1 : K) * x0^4 * x2^2)))
def nf1_9 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1))
def nf1_10 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1^2))
def nf1_11 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^7 * x1^2))
def nf1_12 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^9 * x1^2))
def n1 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (nf1_0 x0 x1 x2) ^ 1 * (nf1_1 x0 x1 x2) ^ 1 * (nf1_2 x0 x1 x2) ^ 1 * (nf1_3 x0 x1 x2) ^ 1 * (nf1_4 x0 x1 x2) ^ 1 * (nf1_5 x0 x1 x2) ^ 1 * (nf1_6 x0 x1 x2) ^ 1 * (nf1_7 x0 x1 x2) ^ 1 * (nf1_8 x0 x1 x2) ^ 1 * (nf1_9 x0 x1 x2) ^ 1 * (nf1_10 x0 x1 x2) ^ 1 * (nf1_11 x0 x1 x2) ^ 1 * (nf1_12 x0 x1 x2) ^ 1
def d1 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2) ^ 1 * (f1 x0 x1 x2) ^ 2 * (f3 x0 x1 x2) ^ 1 * (f4 x0 x1 x2) ^ 1
def m1 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f2 x0 x1 x2) ^ 1
def c1 (x0 x1 x2 : K) : K := n1 x0 x1 x2 * m1 x0 x1 x2
def nf2_0 (x0 x1 x2 : K) : K := ((1 : K) * x1)
def nf2_1 (x0 x1 x2 : K) : K := ((1 : K) * x0)
def nf2_2 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0 * x2))
def nf2_3 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^2 * x1))
def nf2_4 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1))
def nf2_5 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^3 * x1))
def nf2_6 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^4 * x1))
def nf2_7 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1^2))
def nf2_8 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^4 * x1))
def nf2_9 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1))
def nf2_10 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1^2))
def nf2_11 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^7 * x1^2))
def nf2_12 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^9 * x1^2))
def n2 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (nf2_0 x0 x1 x2) ^ 1 * (nf2_1 x0 x1 x2) ^ 3 * (nf2_2 x0 x1 x2) ^ 1 * (nf2_3 x0 x1 x2) ^ 1 * (nf2_4 x0 x1 x2) ^ 1 * (nf2_5 x0 x1 x2) ^ 1 * (nf2_6 x0 x1 x2) ^ 1 * (nf2_7 x0 x1 x2) ^ 1 * (nf2_8 x0 x1 x2) ^ 1 * (nf2_9 x0 x1 x2) ^ 1 * (nf2_10 x0 x1 x2) ^ 1 * (nf2_11 x0 x1 x2) ^ 1 * (nf2_12 x0 x1 x2) ^ 1
def d2 (x0 x1 x2 : K) : K := ((-1 : K) / 1) * (f1 x0 x1 x2) ^ 2 * (f2 x0 x1 x2) ^ 1 * (f3 x0 x1 x2) ^ 1 * (f4 x0 x1 x2) ^ 1
def m2 (x0 x1 x2 : K) : K := ((-1 : K) / 1) * (f0 x0 x1 x2) ^ 1
def c2 (x0 x1 x2 : K) : K := n2 x0 x1 x2 * m2 x0 x1 x2
def common (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2) ^ 1 * (f1 x0 x1 x2) ^ 2 * (f2 x0 x1 x2) ^ 1 * (f3 x0 x1 x2) ^ 1 * (f4 x0 x1 x2) ^ 1
theorem algebra (x0 x1 x2 : K)
    (h0 : d0 x0 x1 x2 ≠ 0)
    (h1 : d1 x0 x1 x2 ≠ 0)
    (h2 : d2 x0 x1 x2 ≠ 0)
    (hc : common x0 x1 x2 ≠ 0) : n0 x0 x1 x2 / d0 x0 x1 x2 + n1 x0 x1 x2 / d1 x0 x1 x2 + n2 x0 x1 x2 / d2 x0 x1 x2 = 0 := by
  have dm0 : d0 x0 x1 x2 * m0 x0 x1 x2 = common x0 x1 x2 := by
    unfold d0 m0 common
    ring
  have e0 : n0 x0 x1 x2 / d0 x0 x1 x2 = c0 x0 x1 x2 / common x0 x1 x2 := by
    apply (div_eq_div_iff h0 hc).2
    rw [← dm0]
    unfold c0
    ring
  have dm1 : d1 x0 x1 x2 * m1 x0 x1 x2 = common x0 x1 x2 := by
    unfold d1 m1 common
    ring
  have e1 : n1 x0 x1 x2 / d1 x0 x1 x2 = c1 x0 x1 x2 / common x0 x1 x2 := by
    apply (div_eq_div_iff h1 hc).2
    rw [← dm1]
    unfold c1
    ring
  have dm2 : d2 x0 x1 x2 * m2 x0 x1 x2 = common x0 x1 x2 := by
    unfold d2 m2 common
    ring
  have e2 : n2 x0 x1 x2 / d2 x0 x1 x2 = c2 x0 x1 x2 / common x0 x1 x2 := by
    apply (div_eq_div_iff h2 hc).2
    rw [← dm2]
    unfold c2
    ring
  rw [e0, e1, e2]
  simp only [← add_div]
  have hz : c0 x0 x1 x2 + c1 x0 x1 x2 + c2 x0 x1 x2 = (0 : K) := by
    simp only [c0, n0, m0, c1, n1, m1, c2, n2, m2, f0, f1, f2, f3, f4, nf0_0, nf0_1, nf0_2, nf0_3, nf0_4, nf0_5, nf0_6, nf0_7, nf0_8, nf0_9, nf0_10, nf1_0, nf1_1, nf1_2, nf1_3, nf1_4, nf1_5, nf1_6, nf1_7, nf1_8, nf1_9, nf1_10, nf1_11, nf1_12, nf2_0, nf2_1, nf2_2, nf2_3, nf2_4, nf2_5, nf2_6, nf2_7, nf2_8, nf2_9, nf2_10, nf2_11, nf2_12]
    ring
  rw [hz, zero_div]
#print axioms algebra
end
end A52Proof1
