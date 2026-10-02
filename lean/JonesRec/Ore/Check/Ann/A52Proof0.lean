import Mathlib
namespace A52Proof0
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {K : Type*} [Field K] [CharZero K]
-- Variable order: q, Q, V
def f0 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^2 * x1 * x2))
def f1 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1 * x2))
def f2 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^4 * x1 * x2))
def f3 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1 * x2))
def f4 (x0 x1 x2 : K) : K := ((1 : K) * x2)
def nf0_0 (x0 x1 x2 : K) : K := ((1 : K) * x1)
def nf0_1 (x0 x1 x2 : K) : K := ((1 : K) * x0)
def nf0_2 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0 * x1))
def nf0_3 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^2 * x1))
def nf0_4 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^3 * x1))
def nf0_5 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^4 * x1))
def nf0_6 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^4 * x1))
def nf0_7 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1))
def nf0_8 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^7 * x1^2))
def nf0_9 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^9 * x1^2))
def n0 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (nf0_0 x0 x1 x2) ^ 7 * (nf0_1 x0 x1 x2) ^ 18 * (nf0_2 x0 x1 x2) ^ 1 * (nf0_3 x0 x1 x2) ^ 1 * (nf0_4 x0 x1 x2) ^ 1 * (nf0_5 x0 x1 x2) ^ 1 * (nf0_6 x0 x1 x2) ^ 1 * (nf0_7 x0 x1 x2) ^ 1 * (nf0_8 x0 x1 x2) ^ 1 * (nf0_9 x0 x1 x2) ^ 1
def d0 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2) ^ 1 * (f1 x0 x1 x2) ^ 1 * (f2 x0 x1 x2) ^ 1 * (f3 x0 x1 x2) ^ 1
def m0 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f4 x0 x1 x2) ^ 2
def c0 (x0 x1 x2 : K) : K := n0 x0 x1 x2 * m0 x0 x1 x2
def nf1_0 (x0 x1 x2 : K) : K := ((1 : K) * x1)
def nf1_1 (x0 x1 x2 : K) : K := ((1 : K) * x0)
def nf1_2 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^2 * x1))
def nf1_3 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^2 * x1))
def nf1_4 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^3 * x1))
def nf1_5 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^4 * x1))
def nf1_6 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^4 * x1))
def nf1_7 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1))
def nf1_8 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^9 * x1^2))
def nf1_9 (x0 x1 x2 : K) : K := ((((((1 : K) + (-2 : K) * x0^2 * x1) + ((-1 : K) * x0^3 * x1^2 + (2 : K) * x0^4 * x1^2)) + (((1 : K) * x0^5 * x1^2 + (2 : K) * x0^5 * x1^3) + ((-1 : K) * x0^6 * x1^3 + ((-1 : K) * x0^7 * x1^2 + (-1 : K) * x0^7 * x1^3)))) + ((((-1 : K) * x0^7 * x1^4 + (2 : K) * x0^9 * x1^3) + ((1 : K) * x0^9 * x1^4 + ((2 : K) * x0^10 * x1^4 + (-1 : K) * x0^11 * x1^4))) + (((-1 : K) * x0^11 * x1^5 + (-1 : K) * x0^12 * x1^4) + ((-3 : K) * x0^12 * x1^5 + ((1 : K) * x0^14 * x1^6 + (1 : K) * x0^15 * x1^6))))))
def n1 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (nf1_0 x0 x1 x2) ^ 2 * (nf1_1 x0 x1 x2) ^ 9 * (nf1_2 x0 x1 x2) ^ 1 * (nf1_3 x0 x1 x2) ^ 1 * (nf1_4 x0 x1 x2) ^ 1 * (nf1_5 x0 x1 x2) ^ 1 * (nf1_6 x0 x1 x2) ^ 1 * (nf1_7 x0 x1 x2) ^ 1 * (nf1_8 x0 x1 x2) ^ 1 * (nf1_9 x0 x1 x2) ^ 1
def d1 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f1 x0 x1 x2) ^ 1 * (f2 x0 x1 x2) ^ 1 * (f3 x0 x1 x2) ^ 1
def m1 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2) ^ 1 * (f4 x0 x1 x2) ^ 2
def c1 (x0 x1 x2 : K) : K := n1 x0 x1 x2 * m1 x0 x1 x2
def nf2_0 (x0 x1 x2 : K) : K := ((1 : K) * x0)
def nf2_1 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^3 * x1))
def nf2_2 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1))
def nf2_3 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^3 * x1))
def nf2_4 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^4 * x1))
def nf2_5 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1^2))
def nf2_6 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1))
def nf2_7 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^9 * x1^2))
def nf2_8 (x0 x1 x2 : K) : K := ((((((1 : K) + (-2 : K) * x0^3 * x1) + ((1 : K) * x0^4 * x1 + (-1 : K) * x0^4 * x1^2)) + (((2 : K) * x0^6 * x1^2 + (-3 : K) * x0^7 * x1^2) + ((1 : K) * x0^7 * x1^3 + (-1 : K) * x0^8 * x1^3))) + ((((-4 : K) * x0^9 * x1^3 + (2 : K) * x0^10 * x1^3) + ((-1 : K) * x0^10 * x1^4 + (-1 : K) * x0^11 * x1^3)) + (((2 : K) * x0^12 * x1^4 + (-3 : K) * x0^13 * x1^4) + ((-2 : K) * x0^15 * x1^5 + ((1 : K) * x0^16 * x1^5 + (1 : K) * x0^18 * x1^6))))))
def n2 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (nf2_0 x0 x1 x2) ^ 3 * (nf2_1 x0 x1 x2) ^ 1 * (nf2_2 x0 x1 x2) ^ 1 * (nf2_3 x0 x1 x2) ^ 1 * (nf2_4 x0 x1 x2) ^ 1 * (nf2_5 x0 x1 x2) ^ 1 * (nf2_6 x0 x1 x2) ^ 1 * (nf2_7 x0 x1 x2) ^ 1 * (nf2_8 x0 x1 x2) ^ 1
def d2 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f2 x0 x1 x2) ^ 1 * (f3 x0 x1 x2) ^ 1
def m2 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2) ^ 1 * (f1 x0 x1 x2) ^ 1 * (f4 x0 x1 x2) ^ 2
def c2 (x0 x1 x2 : K) : K := n2 x0 x1 x2 * m2 x0 x1 x2
def nf3_0 (x0 x1 x2 : K) : K := ((1 : K) * x0)
def nf3_1 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^2 * x1))
def nf3_2 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^4 * x1))
def nf3_3 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1^2))
def nf3_4 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^4 * x1))
def nf3_5 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1))
def nf3_6 (x0 x1 x2 : K) : K := ((((((1 : K) + (1 : K) * x0) + ((-1 : K) * x0^3 * x1 + (-3 : K) * x0^4 * x1)) + (((-1 : K) * x0^5 * x1^2 + (1 : K) * x0^7 * x1^2) + ((2 : K) * x0^8 * x1^2 + ((-1 : K) * x0^9 * x1^2 + (2 : K) * x0^9 * x1^3)))) + ((((-1 : K) * x0^10 * x1^2 + (-1 : K) * x0^10 * x1^3) + ((-1 : K) * x0^11 * x1^3 + ((2 : K) * x0^13 * x1^3 + (-1 : K) * x0^13 * x1^4))) + (((2 : K) * x0^14 * x1^4 + (1 : K) * x0^15 * x1^4) + ((-1 : K) * x0^17 * x1^4 + ((-2 : K) * x0^18 * x1^5 + (1 : K) * x0^22 * x1^6))))))
def n3 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (nf3_0 x0 x1 x2) ^ 1 * (nf3_1 x0 x1 x2) ^ 1 * (nf3_2 x0 x1 x2) ^ 1 * (nf3_3 x0 x1 x2) ^ 1 * (nf3_4 x0 x1 x2) ^ 1 * (nf3_5 x0 x1 x2) ^ 1 * (nf3_6 x0 x1 x2) ^ 1
def d3 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f3 x0 x1 x2) ^ 1
def m3 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2) ^ 1 * (f1 x0 x1 x2) ^ 1 * (f2 x0 x1 x2) ^ 1 * (f4 x0 x1 x2) ^ 2
def c3 (x0 x1 x2 : K) : K := n3 x0 x1 x2 * m3 x0 x1 x2
def nf4_0 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^2 * x1))
def nf4_1 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1^2))
def nf4_2 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1))
def nf4_3 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1^2))
def n4 (x0 x1 x2 : K) : K := ((-1 : K) / 1) * (nf4_0 x0 x1 x2) ^ 1 * (nf4_1 x0 x1 x2) ^ 1 * (nf4_2 x0 x1 x2) ^ 1 * (nf4_3 x0 x1 x2) ^ 1
def d4 (x0 x1 x2 : K) : K := ((1 : K) / 1)
def m4 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2) ^ 1 * (f1 x0 x1 x2) ^ 1 * (f2 x0 x1 x2) ^ 1 * (f3 x0 x1 x2) ^ 1 * (f4 x0 x1 x2) ^ 2
def c4 (x0 x1 x2 : K) : K := n4 x0 x1 x2 * m4 x0 x1 x2
def nf5_0 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0 * x2))
def nf5_1 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^2 * x2))
def nf5_2 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^2 * x1))
def nf5_3 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^3 * x1))
def nf5_4 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1))
def nf5_5 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^3 * x1))
def nf5_6 (x0 x1 x2 : K) : K := (((1 : K) * x2 + (-1 : K) * x0^4 * x1))
def nf5_7 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1^2))
def nf5_8 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^4 * x1))
def nf5_9 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1))
def nf5_10 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1^2))
def nf5_11 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^7 * x1^2))
def nf5_12 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^9 * x1^2))
def n5 (x0 x1 x2 : K) : K := ((-1 : K) / 1) * (nf5_0 x0 x1 x2) ^ 1 * (nf5_1 x0 x1 x2) ^ 1 * (nf5_2 x0 x1 x2) ^ 1 * (nf5_3 x0 x1 x2) ^ 1 * (nf5_4 x0 x1 x2) ^ 1 * (nf5_5 x0 x1 x2) ^ 1 * (nf5_6 x0 x1 x2) ^ 1 * (nf5_7 x0 x1 x2) ^ 1 * (nf5_8 x0 x1 x2) ^ 1 * (nf5_9 x0 x1 x2) ^ 1 * (nf5_10 x0 x1 x2) ^ 1 * (nf5_11 x0 x1 x2) ^ 1 * (nf5_12 x0 x1 x2) ^ 1
def d5 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f2 x0 x1 x2) ^ 1 * (f3 x0 x1 x2) ^ 1 * (f4 x0 x1 x2) ^ 2
def m5 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2) ^ 1 * (f1 x0 x1 x2) ^ 1
def c5 (x0 x1 x2 : K) : K := n5 x0 x1 x2 * m5 x0 x1 x2
def nf6_0 (x0 x1 x2 : K) : K := ((1 : K) * x1)
def nf6_1 (x0 x1 x2 : K) : K := ((1 : K) * x0)
def nf6_2 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^2 * x1))
def nf6_3 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1))
def nf6_4 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^3 * x1))
def nf6_5 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^3 * x1^2))
def nf6_6 (x0 x1 x2 : K) : K := (((1 : K) + (1 : K) * x0^4 * x1))
def nf6_7 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1))
def nf6_8 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^5 * x1^2))
def nf6_9 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^7 * x1^2))
def nf6_10 (x0 x1 x2 : K) : K := (((-1 : K) + (1 : K) * x0^9 * x1^2))
def nf6_11 (x0 x1 x2 : K) : K := ((((((1 : K) * x2 + (1 : K) * x0 * x2) + ((-2 : K) * x0 * x2^2 + ((-1 : K) * x0^2 * x2^2 + (2 : K) * x0^2 * x2^3))) + (((-1 : K) * x0^2 * x1 * x2^2 + ((-1 : K) * x0^3 * x2^4 + (-1 : K) * x0^3 * x1 * x2^2)) + ((2 : K) * x0^3 * x1 * x2^3 + ((-1 : K) * x0^4 * x1 + (1 : K) * x0^4 * x1 * x2^3)))) + ((((-2 : K) * x0^4 * x1 * x2^4 + ((1 : K) * x0^5 * x1 * x2 + (1 : K) * x0^5 * x1 * x2^5)) + ((1 : K) * x0^6 * x1 * x2 + ((-2 : K) * x0^6 * x1 * x2^2 + (1 : K) * x0^6 * x1^2 * x2))) + (((1 : K) * x0^7 * x1 * x2^3 + ((1 : K) * x0^7 * x1^2 * x2 + (-2 : K) * x0^7 * x1^2 * x2^2)) + ((-1 : K) * x0^8 * x1^2 * x2^2 + ((2 : K) * x0^8 * x1^2 * x2^3 + (-1 : K) * x0^9 * x1^2 * x2^4))))))
def n6 (x0 x1 x2 : K) : K := ((1 : K) / 1) * (nf6_0 x0 x1 x2) ^ 1 * (nf6_1 x0 x1 x2) ^ 3 * (nf6_2 x0 x1 x2) ^ 1 * (nf6_3 x0 x1 x2) ^ 1 * (nf6_4 x0 x1 x2) ^ 1 * (nf6_5 x0 x1 x2) ^ 1 * (nf6_6 x0 x1 x2) ^ 1 * (nf6_7 x0 x1 x2) ^ 1 * (nf6_8 x0 x1 x2) ^ 1 * (nf6_9 x0 x1 x2) ^ 1 * (nf6_10 x0 x1 x2) ^ 1 * (nf6_11 x0 x1 x2) ^ 1
def d6 (x0 x1 x2 : K) : K := ((-1 : K) / 1) * (f0 x0 x1 x2) ^ 1 * (f1 x0 x1 x2) ^ 1 * (f2 x0 x1 x2) ^ 1 * (f3 x0 x1 x2) ^ 1 * (f4 x0 x1 x2) ^ 2
def m6 (x0 x1 x2 : K) : K := ((-1 : K) / 1)
def c6 (x0 x1 x2 : K) : K := n6 x0 x1 x2 * m6 x0 x1 x2
def common (x0 x1 x2 : K) : K := ((1 : K) / 1) * (f0 x0 x1 x2) ^ 1 * (f1 x0 x1 x2) ^ 1 * (f2 x0 x1 x2) ^ 1 * (f3 x0 x1 x2) ^ 1 * (f4 x0 x1 x2) ^ 2
theorem algebra (x0 x1 x2 : K)
    (h0 : d0 x0 x1 x2 ≠ 0)
    (h1 : d1 x0 x1 x2 ≠ 0)
    (h2 : d2 x0 x1 x2 ≠ 0)
    (h3 : d3 x0 x1 x2 ≠ 0)
    (h4 : d4 x0 x1 x2 ≠ 0)
    (h5 : d5 x0 x1 x2 ≠ 0)
    (h6 : d6 x0 x1 x2 ≠ 0)
    (hc : common x0 x1 x2 ≠ 0) : n0 x0 x1 x2 / d0 x0 x1 x2 + n1 x0 x1 x2 / d1 x0 x1 x2 + n2 x0 x1 x2 / d2 x0 x1 x2 + n3 x0 x1 x2 / d3 x0 x1 x2 + n4 x0 x1 x2 / d4 x0 x1 x2 + n5 x0 x1 x2 / d5 x0 x1 x2 + n6 x0 x1 x2 / d6 x0 x1 x2 = 0 := by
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
  have dm3 : d3 x0 x1 x2 * m3 x0 x1 x2 = common x0 x1 x2 := by
    unfold d3 m3 common
    ring
  have e3 : n3 x0 x1 x2 / d3 x0 x1 x2 = c3 x0 x1 x2 / common x0 x1 x2 := by
    apply (div_eq_div_iff h3 hc).2
    rw [← dm3]
    unfold c3
    ring
  have dm4 : d4 x0 x1 x2 * m4 x0 x1 x2 = common x0 x1 x2 := by
    unfold d4 m4 common
    ring
  have e4 : n4 x0 x1 x2 / d4 x0 x1 x2 = c4 x0 x1 x2 / common x0 x1 x2 := by
    apply (div_eq_div_iff h4 hc).2
    rw [← dm4]
    unfold c4
    ring
  have dm5 : d5 x0 x1 x2 * m5 x0 x1 x2 = common x0 x1 x2 := by
    unfold d5 m5 common
    ring
  have e5 : n5 x0 x1 x2 / d5 x0 x1 x2 = c5 x0 x1 x2 / common x0 x1 x2 := by
    apply (div_eq_div_iff h5 hc).2
    rw [← dm5]
    unfold c5
    ring
  have dm6 : d6 x0 x1 x2 * m6 x0 x1 x2 = common x0 x1 x2 := by
    unfold d6 m6 common
    ring
  have e6 : n6 x0 x1 x2 / d6 x0 x1 x2 = c6 x0 x1 x2 / common x0 x1 x2 := by
    apply (div_eq_div_iff h6 hc).2
    rw [← dm6]
    unfold c6
    ring
  rw [e0, e1, e2, e3, e4, e5, e6]
  simp only [← add_div]
  have hz : c0 x0 x1 x2 + c1 x0 x1 x2 + c2 x0 x1 x2 + c3 x0 x1 x2 + c4 x0 x1 x2 + c5 x0 x1 x2 + c6 x0 x1 x2 = (0 : K) := by
    simp only [c0, n0, m0, c1, n1, m1, c2, n2, m2, c3, n3, m3, c4, n4, m4, c5, n5, m5, c6, n6, m6, f0, f1, f2, f3, f4, nf0_0, nf0_1, nf0_2, nf0_3, nf0_4, nf0_5, nf0_6, nf0_7, nf0_8, nf0_9, nf1_0, nf1_1, nf1_2, nf1_3, nf1_4, nf1_5, nf1_6, nf1_7, nf1_8, nf1_9, nf2_0, nf2_1, nf2_2, nf2_3, nf2_4, nf2_5, nf2_6, nf2_7, nf2_8, nf3_0, nf3_1, nf3_2, nf3_3, nf3_4, nf3_5, nf3_6, nf4_0, nf4_1, nf4_2, nf4_3, nf5_0, nf5_1, nf5_2, nf5_3, nf5_4, nf5_5, nf5_6, nf5_7, nf5_8, nf5_9, nf5_10, nf5_11, nf5_12, nf6_0, nf6_1, nf6_2, nf6_3, nf6_4, nf6_5, nf6_6, nf6_7, nf6_8, nf6_9, nf6_10, nf6_11]
    ring
  rw [hz, zero_div]
#print axioms algebra
end
end A52Proof0
