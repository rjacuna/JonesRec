import Mathlib
/-! Exact channel certificate algebra.
Variables x0,x1,x2,x3 are v,N=v^n,V=v^k,D=v^channel.
Source support, regular flux conversion, and endpoints remain obligations. -/
namespace NewtonChannelE
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable {K : Type*} [Field K] [CharZero K]
-- Variable order: v, N, V, D
def f0 (x0 x1 x2 x3 : K) : K := ((1 : K) * x3)
def f1 (x0 x1 x2 x3 : K) : K := ((1 : K) * x2)
def f2 (x0 x1 x2 x3 : K) : K := (((-1 : K) + (1 : K) * x0 * x3^2))
def f3 (x0 x1 x2 x3 : K) : K := (((1 : K) + (1 : K) * x0 * x3^2))
def nf0_0 (x0 x1 x2 x3 : K) : K := (((1 : K) * x2 + (-1 : K) * x1))
def nf0_1 (x0 x1 x2 x3 : K) : K := (((1 : K) * x2 + (1 : K) * x1))
def nf0_2 (x0 x1 x2 x3 : K) : K := ((1 : K) * x0)
def nf0_3 (x0 x1 x2 x3 : K) : K := (((-1 : K) + (1 : K) * x0 * x2))
def nf0_4 (x0 x1 x2 x3 : K) : K := (((1 : K) + (1 : K) * x0 * x2))
def nf0_5 (x0 x1 x2 x3 : K) : K := (((-1 : K) + (1 : K) * x0^2 * x1 * x2))
def nf0_6 (x0 x1 x2 x3 : K) : K := (((1 : K) + (1 : K) * x0^2 * x1 * x2))
def n0 (x0 x1 x2 x3 : K) : K := ((-1 : K) / 1) * (nf0_0 x0 x1 x2 x3) ^ 1 * (nf0_1 x0 x1 x2 x3) ^ 1 * (nf0_2 x0 x1 x2 x3) ^ 1 * (nf0_3 x0 x1 x2 x3) ^ 1 * (nf0_4 x0 x1 x2 x3) ^ 1 * (nf0_5 x0 x1 x2 x3) ^ 1 * (nf0_6 x0 x1 x2 x3) ^ 1
def d0 (x0 x1 x2 x3 : K) : K := ((1 : K) / 1)
def m0 (x0 x1 x2 x3 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2 x3) ^ 4 * (f1 x0 x1 x2 x3) ^ 2 * (f2 x0 x1 x2 x3) ^ 1 * (f3 x0 x1 x2 x3) ^ 1
def c0 (x0 x1 x2 x3 : K) : K := n0 x0 x1 x2 x3 * m0 x0 x1 x2 x3
def nf1_0 (x0 x1 x2 x3 : K) : K := (((1 : K) * x3 + (-1 : K) * x2))
def nf1_1 (x0 x1 x2 x3 : K) : K := (((1 : K) * x3 + (1 : K) * x2))
def nf1_2 (x0 x1 x2 x3 : K) : K := ((1 : K) * x0)
def nf1_3 (x0 x1 x2 x3 : K) : K := (((-1 : K) + (1 : K) * x0 * x2 * x3))
def nf1_4 (x0 x1 x2 x3 : K) : K := (((1 : K) + (1 : K) * x0 * x2 * x3))
def nf1_5 (x0 x1 x2 x3 : K) : K := ((((-1 : K) * x2^2 + ((1 : K) * x1^2 + (-1 : K) * x0^2 * x1^2 * x2^2)) + ((1 : K) * x0^4 * x1^2 * x2^4 + ((-1 : K) * x0^4 * x1^4 * x2^2 + (1 : K) * x0^6 * x1^2 * x2^4))))
def n1 (x0 x1 x2 x3 : K) : K := ((-1 : K) / 1) * (nf1_0 x0 x1 x2 x3) ^ 1 * (nf1_1 x0 x1 x2 x3) ^ 1 * (nf1_2 x0 x1 x2 x3) ^ 1 * (nf1_3 x0 x1 x2 x3) ^ 1 * (nf1_4 x0 x1 x2 x3) ^ 1 * (nf1_5 x0 x1 x2 x3) ^ 1
def d1 (x0 x1 x2 x3 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2 x3) ^ 2 * (f1 x0 x1 x2 x3) ^ 2
def m1 (x0 x1 x2 x3 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2 x3) ^ 2 * (f2 x0 x1 x2 x3) ^ 1 * (f3 x0 x1 x2 x3) ^ 1
def c1 (x0 x1 x2 x3 : K) : K := n1 x0 x1 x2 x3 * m1 x0 x1 x2 x3
def nf2_0 (x0 x1 x2 x3 : K) : K := (((1 : K) * x3 + (-1 : K) * x2))
def nf2_1 (x0 x1 x2 x3 : K) : K := (((1 : K) * x3 + (1 : K) * x2))
def nf2_2 (x0 x1 x2 x3 : K) : K := ((1 : K) * x0)
def nf2_3 (x0 x1 x2 x3 : K) : K := ((1 : K) * x1)
def nf2_4 (x0 x1 x2 x3 : K) : K := (((1 : K) * x3 + (-1 : K) * x0 * x2))
def nf2_5 (x0 x1 x2 x3 : K) : K := (((1 : K) * x3 + (1 : K) * x0 * x2))
def nf2_6 (x0 x1 x2 x3 : K) : K := (((-1 : K) + (1 : K) * x0 * x2 * x3))
def nf2_7 (x0 x1 x2 x3 : K) : K := (((1 : K) + (1 : K) * x0 * x2 * x3))
def nf2_8 (x0 x1 x2 x3 : K) : K := (((-1 : K) + (1 : K) * x0^2 * x2 * x3))
def nf2_9 (x0 x1 x2 x3 : K) : K := (((1 : K) + (1 : K) * x0^2 * x2 * x3))
def n2 (x0 x1 x2 x3 : K) : K := ((-1 : K) / 1) * (nf2_0 x0 x1 x2 x3) ^ 1 * (nf2_1 x0 x1 x2 x3) ^ 1 * (nf2_2 x0 x1 x2 x3) ^ 1 * (nf2_3 x0 x1 x2 x3) ^ 2 * (nf2_4 x0 x1 x2 x3) ^ 1 * (nf2_5 x0 x1 x2 x3) ^ 1 * (nf2_6 x0 x1 x2 x3) ^ 1 * (nf2_7 x0 x1 x2 x3) ^ 1 * (nf2_8 x0 x1 x2 x3) ^ 1 * (nf2_9 x0 x1 x2 x3) ^ 1
def d2 (x0 x1 x2 x3 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2 x3) ^ 4 * (f1 x0 x1 x2 x3) ^ 2
def m2 (x0 x1 x2 x3 : K) : K := ((1 : K) / 1) * (f2 x0 x1 x2 x3) ^ 1 * (f3 x0 x1 x2 x3) ^ 1
def c2 (x0 x1 x2 x3 : K) : K := n2 x0 x1 x2 x3 * m2 x0 x1 x2 x3
def nf3_0 (x0 x1 x2 x3 : K) : K := (((1 : K) * x3 + (-1 : K) * x1))
def nf3_1 (x0 x1 x2 x3 : K) : K := (((1 : K) * x3 + (1 : K) * x1))
def nf3_2 (x0 x1 x2 x3 : K) : K := ((1 : K) * x0)
def nf3_3 (x0 x1 x2 x3 : K) : K := (((-1 : K) + (1 : K) * x0 * x3))
def nf3_4 (x0 x1 x2 x3 : K) : K := (((1 : K) + (1 : K) * x0 * x3))
def nf3_5 (x0 x1 x2 x3 : K) : K := (((-1 : K) + (1 : K) * x0 * x2 * x3))
def nf3_6 (x0 x1 x2 x3 : K) : K := (((1 : K) + (1 : K) * x0 * x2 * x3))
def nf3_7 (x0 x1 x2 x3 : K) : K := (((-1 : K) + (1 : K) * x0^2 * x1 * x3))
def nf3_8 (x0 x1 x2 x3 : K) : K := (((1 : K) + (1 : K) * x0^2 * x1 * x3))
def n3 (x0 x1 x2 x3 : K) : K := ((1 : K) / 1) * (nf3_0 x0 x1 x2 x3) ^ 1 * (nf3_1 x0 x1 x2 x3) ^ 1 * (nf3_2 x0 x1 x2 x3) ^ 1 * (nf3_3 x0 x1 x2 x3) ^ 1 * (nf3_4 x0 x1 x2 x3) ^ 1 * (nf3_5 x0 x1 x2 x3) ^ 1 * (nf3_6 x0 x1 x2 x3) ^ 1 * (nf3_7 x0 x1 x2 x3) ^ 1 * (nf3_8 x0 x1 x2 x3) ^ 1
def d3 (x0 x1 x2 x3 : K) : K := ((1 : K) / 1) * (f2 x0 x1 x2 x3) ^ 1 * (f3 x0 x1 x2 x3) ^ 1
def m3 (x0 x1 x2 x3 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2 x3) ^ 4 * (f1 x0 x1 x2 x3) ^ 2
def c3 (x0 x1 x2 x3 : K) : K := n3 x0 x1 x2 x3 * m3 x0 x1 x2 x3
def nf4_0 (x0 x1 x2 x3 : K) : K := (((1 : K) * x3 + (-1 : K) * x2))
def nf4_1 (x0 x1 x2 x3 : K) : K := (((-1 : K) + (1 : K) * x3))
def nf4_2 (x0 x1 x2 x3 : K) : K := (((1 : K) + (1 : K) * x3))
def nf4_3 (x0 x1 x2 x3 : K) : K := (((1 : K) * x3 + (1 : K) * x2))
def nf4_4 (x0 x1 x2 x3 : K) : K := ((1 : K) * x0)
def nf4_5 (x0 x1 x2 x3 : K) : K := (((1 : K) * x3 + (-1 : K) * x0 * x1))
def nf4_6 (x0 x1 x2 x3 : K) : K := (((1 : K) * x3 + (1 : K) * x0 * x1))
def nf4_7 (x0 x1 x2 x3 : K) : K := (((-1 : K) + (1 : K) * x0 * x1 * x3))
def nf4_8 (x0 x1 x2 x3 : K) : K := (((1 : K) + (1 : K) * x0 * x1 * x3))
def n4 (x0 x1 x2 x3 : K) : K := ((1 : K) / 1) * (nf4_0 x0 x1 x2 x3) ^ 1 * (nf4_1 x0 x1 x2 x3) ^ 1 * (nf4_2 x0 x1 x2 x3) ^ 1 * (nf4_3 x0 x1 x2 x3) ^ 1 * (nf4_4 x0 x1 x2 x3) ^ 1 * (nf4_5 x0 x1 x2 x3) ^ 1 * (nf4_6 x0 x1 x2 x3) ^ 1 * (nf4_7 x0 x1 x2 x3) ^ 1 * (nf4_8 x0 x1 x2 x3) ^ 1
def d4 (x0 x1 x2 x3 : K) : K := ((-1 : K) / 1) * (f0 x0 x1 x2 x3) ^ 4 * (f2 x0 x1 x2 x3) ^ 1 * (f3 x0 x1 x2 x3) ^ 1
def m4 (x0 x1 x2 x3 : K) : K := ((-1 : K) / 1) * (f1 x0 x1 x2 x3) ^ 2
def c4 (x0 x1 x2 x3 : K) : K := n4 x0 x1 x2 x3 * m4 x0 x1 x2 x3
def common (x0 x1 x2 x3 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2 x3) ^ 4 * (f1 x0 x1 x2 x3) ^ 2 * (f2 x0 x1 x2 x3) ^ 1 * (f3 x0 x1 x2 x3) ^ 1
theorem algebra (x0 x1 x2 x3 : K)
    (h0 : d0 x0 x1 x2 x3 ≠ 0)
    (h1 : d1 x0 x1 x2 x3 ≠ 0)
    (h2 : d2 x0 x1 x2 x3 ≠ 0)
    (h3 : d3 x0 x1 x2 x3 ≠ 0)
    (h4 : d4 x0 x1 x2 x3 ≠ 0)
    (hc : common x0 x1 x2 x3 ≠ 0) : n0 x0 x1 x2 x3 / d0 x0 x1 x2 x3 + n1 x0 x1 x2 x3 / d1 x0 x1 x2 x3 + n2 x0 x1 x2 x3 / d2 x0 x1 x2 x3 + n3 x0 x1 x2 x3 / d3 x0 x1 x2 x3 + n4 x0 x1 x2 x3 / d4 x0 x1 x2 x3 = 0 := by
  have dm0 : d0 x0 x1 x2 x3 * m0 x0 x1 x2 x3 = common x0 x1 x2 x3 := by
    unfold d0 m0 common
    ring
  have e0 : n0 x0 x1 x2 x3 / d0 x0 x1 x2 x3 = c0 x0 x1 x2 x3 / common x0 x1 x2 x3 := by
    apply (div_eq_div_iff h0 hc).2
    rw [← dm0]
    unfold c0
    ring
  have dm1 : d1 x0 x1 x2 x3 * m1 x0 x1 x2 x3 = common x0 x1 x2 x3 := by
    unfold d1 m1 common
    ring
  have e1 : n1 x0 x1 x2 x3 / d1 x0 x1 x2 x3 = c1 x0 x1 x2 x3 / common x0 x1 x2 x3 := by
    apply (div_eq_div_iff h1 hc).2
    rw [← dm1]
    unfold c1
    ring
  have dm2 : d2 x0 x1 x2 x3 * m2 x0 x1 x2 x3 = common x0 x1 x2 x3 := by
    unfold d2 m2 common
    ring
  have e2 : n2 x0 x1 x2 x3 / d2 x0 x1 x2 x3 = c2 x0 x1 x2 x3 / common x0 x1 x2 x3 := by
    apply (div_eq_div_iff h2 hc).2
    rw [← dm2]
    unfold c2
    ring
  have dm3 : d3 x0 x1 x2 x3 * m3 x0 x1 x2 x3 = common x0 x1 x2 x3 := by
    unfold d3 m3 common
    ring
  have e3 : n3 x0 x1 x2 x3 / d3 x0 x1 x2 x3 = c3 x0 x1 x2 x3 / common x0 x1 x2 x3 := by
    apply (div_eq_div_iff h3 hc).2
    rw [← dm3]
    unfold c3
    ring
  have dm4 : d4 x0 x1 x2 x3 * m4 x0 x1 x2 x3 = common x0 x1 x2 x3 := by
    unfold d4 m4 common
    ring
  have e4 : n4 x0 x1 x2 x3 / d4 x0 x1 x2 x3 = c4 x0 x1 x2 x3 / common x0 x1 x2 x3 := by
    apply (div_eq_div_iff h4 hc).2
    rw [← dm4]
    unfold c4
    ring
  rw [e0, e1, e2, e3, e4]
  simp only [← add_div]
  have hz : c0 x0 x1 x2 x3 + c1 x0 x1 x2 x3 + c2 x0 x1 x2 x3 + c3 x0 x1 x2 x3 + c4 x0 x1 x2 x3 = (0 : K) := by
    simp only [c0, n0, m0, c1, n1, m1, c2, n2, m2, c3, n3, m3, c4, n4, m4, f0, f1, f2, f3, nf0_0, nf0_1, nf0_2, nf0_3, nf0_4, nf0_5, nf0_6, nf1_0, nf1_1, nf1_2, nf1_3, nf1_4, nf1_5, nf2_0, nf2_1, nf2_2, nf2_3, nf2_4, nf2_5, nf2_6, nf2_7, nf2_8, nf2_9, nf3_0, nf3_1, nf3_2, nf3_3, nf3_4, nf3_5, nf3_6, nf3_7, nf3_8, nf4_0, nf4_1, nf4_2, nf4_3, nf4_4, nf4_5, nf4_6, nf4_7, nf4_8]
    ring
  rw [hz, zero_div]
#print axioms algebra
end
end NewtonChannelE
