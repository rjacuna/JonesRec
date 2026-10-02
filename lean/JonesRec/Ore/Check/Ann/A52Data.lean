import JonesRec.Ore.Check.Ann.A52Proof1
import JonesRec.Ore.Check.Ann.A52Proof0
import JonesRec.Ore.Check.Ann.TwistKernel
namespace JonesRec.Ore.Check.A52Data
open TwistKernel
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {K : Type*} [Field K] [CharZero K]
-- Stored operator: 5_2 Ahat, 262 terms, F(n)=J(n+1), Q=q^n.
def a0 (q Q V : K) : K := ((1 : K) * (((1 : K) * Q))^7 * (((1 : K) * q))^18 * ((((-1 : K) + (1 : K) * q * Q)))^1 * ((((1 : K) + (1 : K) * q^4 * Q)))^1 * ((((-1 : K) + (1 : K) * q^7 * Q^2)))^1 * ((((-1 : K) + (1 : K) * q^9 * Q^2)))^1) / ((1 : K))
def a1 (q Q V : K) : K := ((-1 : K) * (((1 : K) * Q))^2 * (((1 : K) * q))^9 * ((((-1 : K) + (1 : K) * q^2 * Q)))^1 * ((((1 : K) + (1 : K) * q^2 * Q)))^1 * ((((1 : K) + (1 : K) * q^4 * Q)))^1 * ((((-1 : K) + (1 : K) * q^9 * Q^2)))^1 * (((((((1 : K) + (-2 : K) * q^2 * Q) + ((-1 : K) * q^3 * Q^2 + (2 : K) * q^4 * Q^2)) + (((1 : K) * q^5 * Q^2 + (2 : K) * q^5 * Q^3) + ((-1 : K) * q^6 * Q^3 + ((-1 : K) * q^7 * Q^2 + (-1 : K) * q^7 * Q^3)))) + ((((-1 : K) * q^7 * Q^4 + (2 : K) * q^9 * Q^3) + ((1 : K) * q^9 * Q^4 + ((2 : K) * q^10 * Q^4 + (-1 : K) * q^11 * Q^4))) + (((-1 : K) * q^11 * Q^5 + (-1 : K) * q^12 * Q^4) + ((-3 : K) * q^12 * Q^5 + ((1 : K) * q^14 * Q^6 + (1 : K) * q^15 * Q^6)))))))^1) / ((1 : K))
def a2 (q Q V : K) : K := ((1 : K) * (((1 : K) * q))^3 * ((((1 : K) + (1 : K) * q^3 * Q)))^1 * ((((-1 : K) + (1 : K) * q^3 * Q)))^2 * ((((-1 : K) + (1 : K) * q^3 * Q^2)))^1 * ((((-1 : K) + (1 : K) * q^9 * Q^2)))^1 * (((((((1 : K) + (-2 : K) * q^3 * Q) + ((1 : K) * q^4 * Q + (-1 : K) * q^4 * Q^2)) + (((2 : K) * q^6 * Q^2 + (-3 : K) * q^7 * Q^2) + ((1 : K) * q^7 * Q^3 + (-1 : K) * q^8 * Q^3))) + ((((-4 : K) * q^9 * Q^3 + (2 : K) * q^10 * Q^3) + ((-1 : K) * q^10 * Q^4 + (-1 : K) * q^11 * Q^3)) + (((2 : K) * q^12 * Q^4 + (-3 : K) * q^13 * Q^4) + ((-2 : K) * q^15 * Q^5 + ((1 : K) * q^16 * Q^5 + (1 : K) * q^18 * Q^6)))))))^1) / ((1 : K))
def a3 (q Q V : K) : K := ((-1 : K) * (((1 : K) * q))^1 * ((((1 : K) + (1 : K) * q^2 * Q)))^1 * ((((-1 : K) + (1 : K) * q^3 * Q^2)))^1 * ((((-1 : K) + (1 : K) * q^4 * Q)))^1 * ((((1 : K) + (1 : K) * q^4 * Q)))^1 * (((((((1 : K) + (1 : K) * q) + ((-1 : K) * q^3 * Q + (-3 : K) * q^4 * Q)) + (((-1 : K) * q^5 * Q^2 + (1 : K) * q^7 * Q^2) + ((2 : K) * q^8 * Q^2 + ((-1 : K) * q^9 * Q^2 + (2 : K) * q^9 * Q^3)))) + ((((-1 : K) * q^10 * Q^2 + (-1 : K) * q^10 * Q^3) + ((-1 : K) * q^11 * Q^3 + ((2 : K) * q^13 * Q^3 + (-1 : K) * q^13 * Q^4))) + (((2 : K) * q^14 * Q^4 + (1 : K) * q^15 * Q^4) + ((-1 : K) * q^17 * Q^4 + ((-2 : K) * q^18 * Q^5 + (1 : K) * q^22 * Q^6)))))))^1) / ((1 : K))
def a4 (q Q V : K) : K := ((-1 : K) * ((((1 : K) + (1 : K) * q^2 * Q)))^1 * ((((-1 : K) + (1 : K) * q^3 * Q^2)))^1 * ((((-1 : K) + (1 : K) * q^5 * Q)))^1 * ((((-1 : K) + (1 : K) * q^5 * Q^2)))^1) / ((1 : K))
def b0 (q Q V : K) : K := ((1 : K) * (((1 : K) * Q))^1 * (((1 : K) * q))^3 * ((((1 : K) + (1 : K) * q^2 * Q)))^1 * ((((-1 : K) + (1 : K) * q^3 * Q)))^1 * ((((1 : K) + (1 : K) * q^3 * Q)))^1 * ((((-1 : K) + (1 : K) * q^3 * Q^2)))^1 * ((((1 : K) + (1 : K) * q^4 * Q)))^1 * ((((-1 : K) + (1 : K) * q^5 * Q)))^1 * ((((-1 : K) + (1 : K) * q^5 * Q^2)))^1 * ((((-1 : K) + (1 : K) * q^7 * Q^2)))^1 * ((((-1 : K) + (1 : K) * q^9 * Q^2)))^1 * (((((((1 : K) * V + (1 : K) * q * V) + ((-2 : K) * q * V^2 + ((-1 : K) * q^2 * V^2 + (2 : K) * q^2 * V^3))) + (((-1 : K) * q^2 * Q * V^2 + ((-1 : K) * q^3 * V^4 + (-1 : K) * q^3 * Q * V^2)) + ((2 : K) * q^3 * Q * V^3 + ((-1 : K) * q^4 * Q + (1 : K) * q^4 * Q * V^3)))) + ((((-2 : K) * q^4 * Q * V^4 + ((1 : K) * q^5 * Q * V + (1 : K) * q^5 * Q * V^5)) + ((1 : K) * q^6 * Q * V + ((-2 : K) * q^6 * Q * V^2 + (1 : K) * q^6 * Q^2 * V))) + (((1 : K) * q^7 * Q * V^3 + ((1 : K) * q^7 * Q^2 * V + (-2 : K) * q^7 * Q^2 * V^2)) + ((-1 : K) * q^8 * Q^2 * V^2 + ((2 : K) * q^8 * Q^2 * V^3 + (-1 : K) * q^9 * Q^2 * V^4)))))))^1) / ((-1 : K) * (((1 : K) * V))^2 * ((((-1 : K) + (1 : K) * q^2 * Q * V)))^1 * ((((-1 : K) + (1 : K) * q^3 * Q * V)))^1 * ((((-1 : K) + (1 : K) * q^4 * Q * V)))^1 * ((((-1 : K) + (1 : K) * q^5 * Q * V)))^1)
def b1 (q Q V : K) : K := ((-1 : K) * (((1 : K) * Q))^1 * (((1 : K) * q))^3 * ((((-1 : K) + (1 : K) * q * V)))^1 * ((((1 : K) + (1 : K) * q^2 * Q)))^1 * ((((-1 : K) + (1 : K) * q^3 * Q)))^1 * ((((1 : K) + (1 : K) * q^3 * Q)))^1 * ((((1 : K) * V + (-1 : K) * q^4 * Q)))^1 * ((((-1 : K) + (1 : K) * q^3 * Q^2)))^1 * ((((1 : K) + (1 : K) * q^4 * Q)))^1 * ((((-1 : K) + (1 : K) * q^5 * Q)))^1 * ((((-1 : K) + (1 : K) * q^5 * Q^2)))^1 * ((((-1 : K) + (1 : K) * q^7 * Q^2)))^1 * ((((-1 : K) + (1 : K) * q^9 * Q^2)))^1) / ((-1 : K) * (((1 : K) * V))^2 * ((((-1 : K) + (1 : K) * q^3 * Q * V)))^1 * ((((-1 : K) + (1 : K) * q^4 * Q * V)))^1 * ((((-1 : K) + (1 : K) * q^5 * Q * V)))^1)
def r4 (q Q V : K) : K := 1
def r3 (q Q V : K) : K := backward q (q^3*Q) V
def r2 (q Q V : K) : K := backward q (q^2*Q) V * r3 q Q V
def r1 (q Q V : K) : K := backward q (q*Q) V * r2 q Q V
def r0 (q Q V : K) : K := backward q Q V * r1 q Q V
def rho (q Q V : K) : K := ratio q (q^4*Q) V
def alpha (q V : K) : K := 1+q-q^2*V+q^4*V^2
def beta (q V : K) : K := -q+q^2*V
theorem rho_closed (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) :
    rho q Q V = q*(1-q^6*Q*V)*(q^4*Q-V)/(q^4*Q) := by
  unfold rho ratio
  field_simp
  <;> ring
theorem normalize0_0 (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) (hV : V ≠ 0)
    (hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*Q*V ≠ 0) :
    a0 q Q V*r0 q Q V = A52Proof0.n0 q Q V / A52Proof0.d0 q Q V := by
  have u1 := hu 1 (by omega) (by omega)
  have u2 := hu 2 (by omega) (by omega)
  have u3 := hu 3 (by omega) (by omega)
  have u4 := hu 4 (by omega) (by omega)
  have v2 := hv 2 (by omega) (by omega)
  have v3 := hv 3 (by omega) (by omega)
  have v4 := hv 4 (by omega) (by omega)
  have v5 := hv 5 (by omega) (by omega)
  have v6 := hv 6 (by omega) (by omega)
  have w2 : q^2*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v2))
  have w3 : q^3*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v3))
  have w4 : q^4*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v4))
  have w5 : q^5*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v5))
  have w6 : q^6*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v6))
  simp only [pow_one] at u1
  have z2 : -1+q^2*Q*V ≠ 0 := by convert w2 using 1 <;> ring
  have vm2 : 1+ -(q^2*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v2
  have z3 : -1+q^3*Q*V ≠ 0 := by convert w3 using 1 <;> ring
  have vm3 : 1+ -(q^3*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v3
  have z4 : -1+q^4*Q*V ≠ 0 := by convert w4 using 1 <;> ring
  have vm4 : 1+ -(q^4*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v4
  have z5 : -1+q^5*Q*V ≠ 0 := by convert w5 using 1 <;> ring
  have vm5 : 1+ -(q^5*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v5
  have z6 : -1+q^6*Q*V ≠ 0 := by convert w6 using 1 <;> ring
  have vm6 : 1+ -(q^6*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v6
  have ul0 : 1-q*(Q) ≠ 0 := by convert u1 using 1 <;> ring
  have vl0 : 1-q^2*(Q)*V ≠ 0 := by convert v2 using 1 <;> ring
  have ul1 : 1-q*(q*Q) ≠ 0 := by convert u2 using 1 <;> ring
  have vl1 : 1-q^2*(q*Q)*V ≠ 0 := by convert v3 using 1 <;> ring
  have ul2 : 1-q*(q^2*Q) ≠ 0 := by convert u3 using 1 <;> ring
  have vl2 : 1-q^2*(q^2*Q)*V ≠ 0 := by convert v4 using 1 <;> ring
  have ul3 : 1-q*(q^3*Q) ≠ 0 := by convert u4 using 1 <;> ring
  have vl3 : 1-q^2*(q^3*Q)*V ≠ 0 := by convert v5 using 1 <;> ring
  have zl2 : -1+q^2*Q*(q*V) ≠ 0 := by convert z3 using 1 <;> ring
  have zl3 : -1+q^3*Q*(q*V) ≠ 0 := by convert z4 using 1 <;> ring
  have zl4 : -1+q^4*Q*(q*V) ≠ 0 := by convert z5 using 1 <;> ring
  have zl5 : -1+q^5*Q*(q*V) ≠ 0 := by convert z6 using 1 <;> ring
  try simp only [rho_closed q Q V hq hQ]
  simp only [a0, a1, a2, a3, a4, b0, b1, r0, r1, r2, r3, r4, backward, alpha, beta, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4, A52Proof0.nf0_0, A52Proof0.nf0_1, A52Proof0.nf0_2, A52Proof0.nf0_3, A52Proof0.nf0_4, A52Proof0.nf0_5, A52Proof0.nf0_6, A52Proof0.nf0_7, A52Proof0.nf0_8, A52Proof0.nf0_9, A52Proof0.n0, A52Proof0.d0]
  try simp only [div_div,div_one, ← mul_div_mul_comm, div_mul_eq_mul_div, ← mul_div_assoc, ← neg_div]
  apply (div_eq_div_iff ?_ ?_).2
  all_goals first | (simp_all [mul_ne_zero_iff,sub_eq_add_neg,add_comm]; done) | ring
theorem normalize0_1 (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) (hV : V ≠ 0)
    (hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*Q*V ≠ 0) :
    a1 q Q V*r1 q Q V = A52Proof0.n1 q Q V / A52Proof0.d1 q Q V := by
  have u1 := hu 1 (by omega) (by omega)
  have u2 := hu 2 (by omega) (by omega)
  have u3 := hu 3 (by omega) (by omega)
  have u4 := hu 4 (by omega) (by omega)
  have v2 := hv 2 (by omega) (by omega)
  have v3 := hv 3 (by omega) (by omega)
  have v4 := hv 4 (by omega) (by omega)
  have v5 := hv 5 (by omega) (by omega)
  have v6 := hv 6 (by omega) (by omega)
  have w2 : q^2*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v2))
  have w3 : q^3*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v3))
  have w4 : q^4*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v4))
  have w5 : q^5*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v5))
  have w6 : q^6*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v6))
  simp only [pow_one] at u1
  have z2 : -1+q^2*Q*V ≠ 0 := by convert w2 using 1 <;> ring
  have vm2 : 1+ -(q^2*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v2
  have z3 : -1+q^3*Q*V ≠ 0 := by convert w3 using 1 <;> ring
  have vm3 : 1+ -(q^3*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v3
  have z4 : -1+q^4*Q*V ≠ 0 := by convert w4 using 1 <;> ring
  have vm4 : 1+ -(q^4*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v4
  have z5 : -1+q^5*Q*V ≠ 0 := by convert w5 using 1 <;> ring
  have vm5 : 1+ -(q^5*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v5
  have z6 : -1+q^6*Q*V ≠ 0 := by convert w6 using 1 <;> ring
  have vm6 : 1+ -(q^6*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v6
  have ul0 : 1-q*(Q) ≠ 0 := by convert u1 using 1 <;> ring
  have vl0 : 1-q^2*(Q)*V ≠ 0 := by convert v2 using 1 <;> ring
  have ul1 : 1-q*(q*Q) ≠ 0 := by convert u2 using 1 <;> ring
  have vl1 : 1-q^2*(q*Q)*V ≠ 0 := by convert v3 using 1 <;> ring
  have ul2 : 1-q*(q^2*Q) ≠ 0 := by convert u3 using 1 <;> ring
  have vl2 : 1-q^2*(q^2*Q)*V ≠ 0 := by convert v4 using 1 <;> ring
  have ul3 : 1-q*(q^3*Q) ≠ 0 := by convert u4 using 1 <;> ring
  have vl3 : 1-q^2*(q^3*Q)*V ≠ 0 := by convert v5 using 1 <;> ring
  have zl2 : -1+q^2*Q*(q*V) ≠ 0 := by convert z3 using 1 <;> ring
  have zl3 : -1+q^3*Q*(q*V) ≠ 0 := by convert z4 using 1 <;> ring
  have zl4 : -1+q^4*Q*(q*V) ≠ 0 := by convert z5 using 1 <;> ring
  have zl5 : -1+q^5*Q*(q*V) ≠ 0 := by convert z6 using 1 <;> ring
  try simp only [rho_closed q Q V hq hQ]
  simp only [a0, a1, a2, a3, a4, b0, b1, r0, r1, r2, r3, r4, backward, alpha, beta, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4, A52Proof0.nf1_0, A52Proof0.nf1_1, A52Proof0.nf1_2, A52Proof0.nf1_3, A52Proof0.nf1_4, A52Proof0.nf1_5, A52Proof0.nf1_6, A52Proof0.nf1_7, A52Proof0.nf1_8, A52Proof0.nf1_9, A52Proof0.n1, A52Proof0.d1]
  try simp only [div_div,div_one, ← mul_div_mul_comm, div_mul_eq_mul_div, ← mul_div_assoc, ← neg_div]
  apply (div_eq_div_iff ?_ ?_).2
  all_goals first | (simp_all [mul_ne_zero_iff,sub_eq_add_neg,add_comm]; done) | ring
theorem normalize0_2 (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) (hV : V ≠ 0)
    (hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*Q*V ≠ 0) :
    a2 q Q V*r2 q Q V = A52Proof0.n2 q Q V / A52Proof0.d2 q Q V := by
  have u1 := hu 1 (by omega) (by omega)
  have u2 := hu 2 (by omega) (by omega)
  have u3 := hu 3 (by omega) (by omega)
  have u4 := hu 4 (by omega) (by omega)
  have v2 := hv 2 (by omega) (by omega)
  have v3 := hv 3 (by omega) (by omega)
  have v4 := hv 4 (by omega) (by omega)
  have v5 := hv 5 (by omega) (by omega)
  have v6 := hv 6 (by omega) (by omega)
  have w2 : q^2*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v2))
  have w3 : q^3*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v3))
  have w4 : q^4*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v4))
  have w5 : q^5*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v5))
  have w6 : q^6*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v6))
  simp only [pow_one] at u1
  have z2 : -1+q^2*Q*V ≠ 0 := by convert w2 using 1 <;> ring
  have vm2 : 1+ -(q^2*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v2
  have z3 : -1+q^3*Q*V ≠ 0 := by convert w3 using 1 <;> ring
  have vm3 : 1+ -(q^3*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v3
  have z4 : -1+q^4*Q*V ≠ 0 := by convert w4 using 1 <;> ring
  have vm4 : 1+ -(q^4*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v4
  have z5 : -1+q^5*Q*V ≠ 0 := by convert w5 using 1 <;> ring
  have vm5 : 1+ -(q^5*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v5
  have z6 : -1+q^6*Q*V ≠ 0 := by convert w6 using 1 <;> ring
  have vm6 : 1+ -(q^6*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v6
  have ul0 : 1-q*(Q) ≠ 0 := by convert u1 using 1 <;> ring
  have vl0 : 1-q^2*(Q)*V ≠ 0 := by convert v2 using 1 <;> ring
  have ul1 : 1-q*(q*Q) ≠ 0 := by convert u2 using 1 <;> ring
  have vl1 : 1-q^2*(q*Q)*V ≠ 0 := by convert v3 using 1 <;> ring
  have ul2 : 1-q*(q^2*Q) ≠ 0 := by convert u3 using 1 <;> ring
  have vl2 : 1-q^2*(q^2*Q)*V ≠ 0 := by convert v4 using 1 <;> ring
  have ul3 : 1-q*(q^3*Q) ≠ 0 := by convert u4 using 1 <;> ring
  have vl3 : 1-q^2*(q^3*Q)*V ≠ 0 := by convert v5 using 1 <;> ring
  have zl2 : -1+q^2*Q*(q*V) ≠ 0 := by convert z3 using 1 <;> ring
  have zl3 : -1+q^3*Q*(q*V) ≠ 0 := by convert z4 using 1 <;> ring
  have zl4 : -1+q^4*Q*(q*V) ≠ 0 := by convert z5 using 1 <;> ring
  have zl5 : -1+q^5*Q*(q*V) ≠ 0 := by convert z6 using 1 <;> ring
  try simp only [rho_closed q Q V hq hQ]
  simp only [a0, a1, a2, a3, a4, b0, b1, r0, r1, r2, r3, r4, backward, alpha, beta, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4, A52Proof0.nf2_0, A52Proof0.nf2_1, A52Proof0.nf2_2, A52Proof0.nf2_3, A52Proof0.nf2_4, A52Proof0.nf2_5, A52Proof0.nf2_6, A52Proof0.nf2_7, A52Proof0.nf2_8, A52Proof0.n2, A52Proof0.d2]
  try simp only [div_div,div_one, ← mul_div_mul_comm, div_mul_eq_mul_div, ← mul_div_assoc, ← neg_div]
  apply (div_eq_div_iff ?_ ?_).2
  all_goals first | (simp_all [mul_ne_zero_iff,sub_eq_add_neg,add_comm]; done) | ring
theorem normalize0_3 (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) (hV : V ≠ 0)
    (hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*Q*V ≠ 0) :
    a3 q Q V*r3 q Q V = A52Proof0.n3 q Q V / A52Proof0.d3 q Q V := by
  have u1 := hu 1 (by omega) (by omega)
  have u2 := hu 2 (by omega) (by omega)
  have u3 := hu 3 (by omega) (by omega)
  have u4 := hu 4 (by omega) (by omega)
  have v2 := hv 2 (by omega) (by omega)
  have v3 := hv 3 (by omega) (by omega)
  have v4 := hv 4 (by omega) (by omega)
  have v5 := hv 5 (by omega) (by omega)
  have v6 := hv 6 (by omega) (by omega)
  have w2 : q^2*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v2))
  have w3 : q^3*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v3))
  have w4 : q^4*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v4))
  have w5 : q^5*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v5))
  have w6 : q^6*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v6))
  simp only [pow_one] at u1
  have z2 : -1+q^2*Q*V ≠ 0 := by convert w2 using 1 <;> ring
  have vm2 : 1+ -(q^2*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v2
  have z3 : -1+q^3*Q*V ≠ 0 := by convert w3 using 1 <;> ring
  have vm3 : 1+ -(q^3*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v3
  have z4 : -1+q^4*Q*V ≠ 0 := by convert w4 using 1 <;> ring
  have vm4 : 1+ -(q^4*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v4
  have z5 : -1+q^5*Q*V ≠ 0 := by convert w5 using 1 <;> ring
  have vm5 : 1+ -(q^5*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v5
  have z6 : -1+q^6*Q*V ≠ 0 := by convert w6 using 1 <;> ring
  have vm6 : 1+ -(q^6*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v6
  have ul0 : 1-q*(Q) ≠ 0 := by convert u1 using 1 <;> ring
  have vl0 : 1-q^2*(Q)*V ≠ 0 := by convert v2 using 1 <;> ring
  have ul1 : 1-q*(q*Q) ≠ 0 := by convert u2 using 1 <;> ring
  have vl1 : 1-q^2*(q*Q)*V ≠ 0 := by convert v3 using 1 <;> ring
  have ul2 : 1-q*(q^2*Q) ≠ 0 := by convert u3 using 1 <;> ring
  have vl2 : 1-q^2*(q^2*Q)*V ≠ 0 := by convert v4 using 1 <;> ring
  have ul3 : 1-q*(q^3*Q) ≠ 0 := by convert u4 using 1 <;> ring
  have vl3 : 1-q^2*(q^3*Q)*V ≠ 0 := by convert v5 using 1 <;> ring
  have zl2 : -1+q^2*Q*(q*V) ≠ 0 := by convert z3 using 1 <;> ring
  have zl3 : -1+q^3*Q*(q*V) ≠ 0 := by convert z4 using 1 <;> ring
  have zl4 : -1+q^4*Q*(q*V) ≠ 0 := by convert z5 using 1 <;> ring
  have zl5 : -1+q^5*Q*(q*V) ≠ 0 := by convert z6 using 1 <;> ring
  try simp only [rho_closed q Q V hq hQ]
  simp only [a0, a1, a2, a3, a4, b0, b1, r0, r1, r2, r3, r4, backward, alpha, beta, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4, A52Proof0.nf3_0, A52Proof0.nf3_1, A52Proof0.nf3_2, A52Proof0.nf3_3, A52Proof0.nf3_4, A52Proof0.nf3_5, A52Proof0.nf3_6, A52Proof0.n3, A52Proof0.d3]
  try simp only [div_div,div_one, ← mul_div_mul_comm, div_mul_eq_mul_div, ← mul_div_assoc, ← neg_div]
  apply (div_eq_div_iff ?_ ?_).2
  all_goals first | (simp_all [mul_ne_zero_iff,sub_eq_add_neg,add_comm]; done) | ring
theorem normalize0_4 (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) (hV : V ≠ 0)
    (hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*Q*V ≠ 0) :
    a4 q Q V*r4 q Q V = A52Proof0.n4 q Q V / A52Proof0.d4 q Q V := by
  have u1 := hu 1 (by omega) (by omega)
  have u2 := hu 2 (by omega) (by omega)
  have u3 := hu 3 (by omega) (by omega)
  have u4 := hu 4 (by omega) (by omega)
  have v2 := hv 2 (by omega) (by omega)
  have v3 := hv 3 (by omega) (by omega)
  have v4 := hv 4 (by omega) (by omega)
  have v5 := hv 5 (by omega) (by omega)
  have v6 := hv 6 (by omega) (by omega)
  have w2 : q^2*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v2))
  have w3 : q^3*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v3))
  have w4 : q^4*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v4))
  have w5 : q^5*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v5))
  have w6 : q^6*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v6))
  simp only [pow_one] at u1
  have z2 : -1+q^2*Q*V ≠ 0 := by convert w2 using 1 <;> ring
  have vm2 : 1+ -(q^2*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v2
  have z3 : -1+q^3*Q*V ≠ 0 := by convert w3 using 1 <;> ring
  have vm3 : 1+ -(q^3*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v3
  have z4 : -1+q^4*Q*V ≠ 0 := by convert w4 using 1 <;> ring
  have vm4 : 1+ -(q^4*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v4
  have z5 : -1+q^5*Q*V ≠ 0 := by convert w5 using 1 <;> ring
  have vm5 : 1+ -(q^5*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v5
  have z6 : -1+q^6*Q*V ≠ 0 := by convert w6 using 1 <;> ring
  have vm6 : 1+ -(q^6*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v6
  have ul0 : 1-q*(Q) ≠ 0 := by convert u1 using 1 <;> ring
  have vl0 : 1-q^2*(Q)*V ≠ 0 := by convert v2 using 1 <;> ring
  have ul1 : 1-q*(q*Q) ≠ 0 := by convert u2 using 1 <;> ring
  have vl1 : 1-q^2*(q*Q)*V ≠ 0 := by convert v3 using 1 <;> ring
  have ul2 : 1-q*(q^2*Q) ≠ 0 := by convert u3 using 1 <;> ring
  have vl2 : 1-q^2*(q^2*Q)*V ≠ 0 := by convert v4 using 1 <;> ring
  have ul3 : 1-q*(q^3*Q) ≠ 0 := by convert u4 using 1 <;> ring
  have vl3 : 1-q^2*(q^3*Q)*V ≠ 0 := by convert v5 using 1 <;> ring
  have zl2 : -1+q^2*Q*(q*V) ≠ 0 := by convert z3 using 1 <;> ring
  have zl3 : -1+q^3*Q*(q*V) ≠ 0 := by convert z4 using 1 <;> ring
  have zl4 : -1+q^4*Q*(q*V) ≠ 0 := by convert z5 using 1 <;> ring
  have zl5 : -1+q^5*Q*(q*V) ≠ 0 := by convert z6 using 1 <;> ring
  try simp only [rho_closed q Q V hq hQ]
  simp only [a0, a1, a2, a3, a4, b0, b1, r0, r1, r2, r3, r4, backward, alpha, beta, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4, A52Proof0.nf4_0, A52Proof0.nf4_1, A52Proof0.nf4_2, A52Proof0.nf4_3, A52Proof0.n4, A52Proof0.d4]
  try simp only [div_div,div_one, ← mul_div_mul_comm, div_mul_eq_mul_div, ← mul_div_assoc, ← neg_div]
  ring
theorem normalize0_5 (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) (hV : V ≠ 0)
    (hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*Q*V ≠ 0) :
    -(rho q Q V*b1 q Q (q*V)*beta q V) = A52Proof0.n5 q Q V / A52Proof0.d5 q Q V := by
  have u1 := hu 1 (by omega) (by omega)
  have u2 := hu 2 (by omega) (by omega)
  have u3 := hu 3 (by omega) (by omega)
  have u4 := hu 4 (by omega) (by omega)
  have v2 := hv 2 (by omega) (by omega)
  have v3 := hv 3 (by omega) (by omega)
  have v4 := hv 4 (by omega) (by omega)
  have v5 := hv 5 (by omega) (by omega)
  have v6 := hv 6 (by omega) (by omega)
  have w2 : q^2*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v2))
  have w3 : q^3*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v3))
  have w4 : q^4*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v4))
  have w5 : q^5*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v5))
  have w6 : q^6*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v6))
  simp only [pow_one] at u1
  have z2 : -1+q^2*Q*V ≠ 0 := by convert w2 using 1 <;> ring
  have vm2 : 1+ -(q^2*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v2
  have z3 : -1+q^3*Q*V ≠ 0 := by convert w3 using 1 <;> ring
  have vm3 : 1+ -(q^3*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v3
  have z4 : -1+q^4*Q*V ≠ 0 := by convert w4 using 1 <;> ring
  have vm4 : 1+ -(q^4*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v4
  have z5 : -1+q^5*Q*V ≠ 0 := by convert w5 using 1 <;> ring
  have vm5 : 1+ -(q^5*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v5
  have z6 : -1+q^6*Q*V ≠ 0 := by convert w6 using 1 <;> ring
  have vm6 : 1+ -(q^6*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v6
  have ul0 : 1-q*(Q) ≠ 0 := by convert u1 using 1 <;> ring
  have vl0 : 1-q^2*(Q)*V ≠ 0 := by convert v2 using 1 <;> ring
  have ul1 : 1-q*(q*Q) ≠ 0 := by convert u2 using 1 <;> ring
  have vl1 : 1-q^2*(q*Q)*V ≠ 0 := by convert v3 using 1 <;> ring
  have ul2 : 1-q*(q^2*Q) ≠ 0 := by convert u3 using 1 <;> ring
  have vl2 : 1-q^2*(q^2*Q)*V ≠ 0 := by convert v4 using 1 <;> ring
  have ul3 : 1-q*(q^3*Q) ≠ 0 := by convert u4 using 1 <;> ring
  have vl3 : 1-q^2*(q^3*Q)*V ≠ 0 := by convert v5 using 1 <;> ring
  have zl2 : -1+q^2*Q*(q*V) ≠ 0 := by convert z3 using 1 <;> ring
  have zl3 : -1+q^3*Q*(q*V) ≠ 0 := by convert z4 using 1 <;> ring
  have zl4 : -1+q^4*Q*(q*V) ≠ 0 := by convert z5 using 1 <;> ring
  have zl5 : -1+q^5*Q*(q*V) ≠ 0 := by convert z6 using 1 <;> ring
  try simp only [rho_closed q Q V hq hQ]
  simp only [a0, a1, a2, a3, a4, b0, b1, r0, r1, r2, r3, r4, backward, alpha, beta, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4, A52Proof0.nf5_0, A52Proof0.nf5_1, A52Proof0.nf5_2, A52Proof0.nf5_3, A52Proof0.nf5_4, A52Proof0.nf5_5, A52Proof0.nf5_6, A52Proof0.nf5_7, A52Proof0.nf5_8, A52Proof0.nf5_9, A52Proof0.nf5_10, A52Proof0.nf5_11, A52Proof0.nf5_12, A52Proof0.n5, A52Proof0.d5]
  try simp only [div_div,div_one, ← mul_div_mul_comm, div_mul_eq_mul_div, ← mul_div_assoc, ← neg_div]
  apply (div_eq_div_iff ?_ ?_).2
  all_goals first | (simp_all [mul_ne_zero_iff,sub_eq_add_neg,add_comm]; done) | ring
theorem normalize0_6 (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) (hV : V ≠ 0)
    (hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*Q*V ≠ 0) :
    b0 q Q V = A52Proof0.n6 q Q V / A52Proof0.d6 q Q V := by
  have u1 := hu 1 (by omega) (by omega)
  have u2 := hu 2 (by omega) (by omega)
  have u3 := hu 3 (by omega) (by omega)
  have u4 := hu 4 (by omega) (by omega)
  have v2 := hv 2 (by omega) (by omega)
  have v3 := hv 3 (by omega) (by omega)
  have v4 := hv 4 (by omega) (by omega)
  have v5 := hv 5 (by omega) (by omega)
  have v6 := hv 6 (by omega) (by omega)
  have w2 : q^2*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v2))
  have w3 : q^3*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v3))
  have w4 : q^4*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v4))
  have w5 : q^5*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v5))
  have w6 : q^6*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v6))
  simp only [pow_one] at u1
  have z2 : -1+q^2*Q*V ≠ 0 := by convert w2 using 1 <;> ring
  have vm2 : 1+ -(q^2*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v2
  have z3 : -1+q^3*Q*V ≠ 0 := by convert w3 using 1 <;> ring
  have vm3 : 1+ -(q^3*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v3
  have z4 : -1+q^4*Q*V ≠ 0 := by convert w4 using 1 <;> ring
  have vm4 : 1+ -(q^4*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v4
  have z5 : -1+q^5*Q*V ≠ 0 := by convert w5 using 1 <;> ring
  have vm5 : 1+ -(q^5*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v5
  have z6 : -1+q^6*Q*V ≠ 0 := by convert w6 using 1 <;> ring
  have vm6 : 1+ -(q^6*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v6
  have ul0 : 1-q*(Q) ≠ 0 := by convert u1 using 1 <;> ring
  have vl0 : 1-q^2*(Q)*V ≠ 0 := by convert v2 using 1 <;> ring
  have ul1 : 1-q*(q*Q) ≠ 0 := by convert u2 using 1 <;> ring
  have vl1 : 1-q^2*(q*Q)*V ≠ 0 := by convert v3 using 1 <;> ring
  have ul2 : 1-q*(q^2*Q) ≠ 0 := by convert u3 using 1 <;> ring
  have vl2 : 1-q^2*(q^2*Q)*V ≠ 0 := by convert v4 using 1 <;> ring
  have ul3 : 1-q*(q^3*Q) ≠ 0 := by convert u4 using 1 <;> ring
  have vl3 : 1-q^2*(q^3*Q)*V ≠ 0 := by convert v5 using 1 <;> ring
  have zl2 : -1+q^2*Q*(q*V) ≠ 0 := by convert z3 using 1 <;> ring
  have zl3 : -1+q^3*Q*(q*V) ≠ 0 := by convert z4 using 1 <;> ring
  have zl4 : -1+q^4*Q*(q*V) ≠ 0 := by convert z5 using 1 <;> ring
  have zl5 : -1+q^5*Q*(q*V) ≠ 0 := by convert z6 using 1 <;> ring
  try simp only [rho_closed q Q V hq hQ]
  simp only [a0, a1, a2, a3, a4, b0, b1, r0, r1, r2, r3, r4, backward, alpha, beta, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4, A52Proof0.nf6_0, A52Proof0.nf6_1, A52Proof0.nf6_2, A52Proof0.nf6_3, A52Proof0.nf6_4, A52Proof0.nf6_5, A52Proof0.nf6_6, A52Proof0.nf6_7, A52Proof0.nf6_8, A52Proof0.nf6_9, A52Proof0.nf6_10, A52Proof0.nf6_11, A52Proof0.n6, A52Proof0.d6]
  try simp only [div_div,div_one, ← mul_div_mul_comm, div_mul_eq_mul_div, ← mul_div_assoc, ← neg_div]
  apply (div_eq_div_iff ?_ ?_).2
  all_goals first | (simp_all [mul_ne_zero_iff,sub_eq_add_neg,add_comm]; done) | ring
theorem coordinate0 (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) (hV : V ≠ 0)
    (hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*Q*V ≠ 0) :
    a0 q Q V*r0 q Q V + a1 q Q V*r1 q Q V + a2 q Q V*r2 q Q V + a3 q Q V*r3 q Q V + a4 q Q V*r4 q Q V = rho q Q V*b1 q Q (q*V)*beta q V-b0 q Q V := by
  have u1 := hu 1 (by omega) (by omega)
  have u2 := hu 2 (by omega) (by omega)
  have u3 := hu 3 (by omega) (by omega)
  have u4 := hu 4 (by omega) (by omega)
  have v2 := hv 2 (by omega) (by omega)
  have v3 := hv 3 (by omega) (by omega)
  have v4 := hv 4 (by omega) (by omega)
  have v5 := hv 5 (by omega) (by omega)
  have v6 := hv 6 (by omega) (by omega)
  have w2 : q^2*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v2))
  have w3 : q^3*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v3))
  have w4 : q^4*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v4))
  have w5 : q^5*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v5))
  have w6 : q^6*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v6))
  simp only [pow_one] at u1
  have z2 : -1+q^2*Q*V ≠ 0 := by convert w2 using 1 <;> ring
  have vm2 : 1+ -(q^2*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v2
  have z3 : -1+q^3*Q*V ≠ 0 := by convert w3 using 1 <;> ring
  have vm3 : 1+ -(q^3*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v3
  have z4 : -1+q^4*Q*V ≠ 0 := by convert w4 using 1 <;> ring
  have vm4 : 1+ -(q^4*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v4
  have z5 : -1+q^5*Q*V ≠ 0 := by convert w5 using 1 <;> ring
  have vm5 : 1+ -(q^5*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v5
  have z6 : -1+q^6*Q*V ≠ 0 := by convert w6 using 1 <;> ring
  have vm6 : 1+ -(q^6*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v6
  have ul0 : 1-q*(Q) ≠ 0 := by convert u1 using 1 <;> ring
  have vl0 : 1-q^2*(Q)*V ≠ 0 := by convert v2 using 1 <;> ring
  have ul1 : 1-q*(q*Q) ≠ 0 := by convert u2 using 1 <;> ring
  have vl1 : 1-q^2*(q*Q)*V ≠ 0 := by convert v3 using 1 <;> ring
  have ul2 : 1-q*(q^2*Q) ≠ 0 := by convert u3 using 1 <;> ring
  have vl2 : 1-q^2*(q^2*Q)*V ≠ 0 := by convert v4 using 1 <;> ring
  have ul3 : 1-q*(q^3*Q) ≠ 0 := by convert u4 using 1 <;> ring
  have vl3 : 1-q^2*(q^3*Q)*V ≠ 0 := by convert v5 using 1 <;> ring
  have zl2 : -1+q^2*Q*(q*V) ≠ 0 := by convert z3 using 1 <;> ring
  have zl3 : -1+q^3*Q*(q*V) ≠ 0 := by convert z4 using 1 <;> ring
  have zl4 : -1+q^4*Q*(q*V) ≠ 0 := by convert z5 using 1 <;> ring
  have zl5 : -1+q^5*Q*(q*V) ≠ 0 := by convert z6 using 1 <;> ring
  have d0 : A52Proof0.d0 q Q V ≠ 0 := by
    simp [A52Proof0.d0, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4,hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]
  have d1 : A52Proof0.d1 q Q V ≠ 0 := by
    simp [A52Proof0.d1, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4,hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]
  have d2 : A52Proof0.d2 q Q V ≠ 0 := by
    simp [A52Proof0.d2, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4,hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]
  have d3 : A52Proof0.d3 q Q V ≠ 0 := by
    simp [A52Proof0.d3, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4,hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]
  have d4 : A52Proof0.d4 q Q V ≠ 0 := by
    simp [A52Proof0.d4, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4,hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]
  have d5 : A52Proof0.d5 q Q V ≠ 0 := by
    simp [A52Proof0.d5, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4,hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]
  have d6 : A52Proof0.d6 q Q V ≠ 0 := by
    simp [A52Proof0.d6, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4,hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]
  have dc : A52Proof0.common q Q V ≠ 0 := by
    simp [A52Proof0.common, A52Proof0.f0, A52Proof0.f1, A52Proof0.f2, A52Proof0.f3, A52Proof0.f4,hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]
  have hz := A52Proof0.algebra q Q V d0 d1 d2 d3 d4 d5 d6 dc
  rw [← normalize0_0 q Q V hq hQ hV hu hv, ← normalize0_1 q Q V hq hQ hV hu hv, ← normalize0_2 q Q V hq hQ hV hu hv, ← normalize0_3 q Q V hq hQ hV hu hv, ← normalize0_4 q Q V hq hQ hV hu hv, ← normalize0_5 q Q V hq hQ hV hu hv, ← normalize0_6 q Q V hq hQ hV hu hv] at hz
  linear_combination hz
theorem normalize1_0 (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) (hV : V ≠ 0)
    (hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*Q*V ≠ 0) :
    rho q Q V*b0 q Q (q*V) = A52Proof1.n0 q Q V / A52Proof1.d0 q Q V := by
  have u1 := hu 1 (by omega) (by omega)
  have u2 := hu 2 (by omega) (by omega)
  have u3 := hu 3 (by omega) (by omega)
  have u4 := hu 4 (by omega) (by omega)
  have v2 := hv 2 (by omega) (by omega)
  have v3 := hv 3 (by omega) (by omega)
  have v4 := hv 4 (by omega) (by omega)
  have v5 := hv 5 (by omega) (by omega)
  have v6 := hv 6 (by omega) (by omega)
  have w2 : q^2*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v2))
  have w3 : q^3*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v3))
  have w4 : q^4*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v4))
  have w5 : q^5*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v5))
  have w6 : q^6*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v6))
  simp only [pow_one] at u1
  have z2 : -1+q^2*Q*V ≠ 0 := by convert w2 using 1 <;> ring
  have vm2 : 1+ -(q^2*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v2
  have z3 : -1+q^3*Q*V ≠ 0 := by convert w3 using 1 <;> ring
  have vm3 : 1+ -(q^3*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v3
  have z4 : -1+q^4*Q*V ≠ 0 := by convert w4 using 1 <;> ring
  have vm4 : 1+ -(q^4*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v4
  have z5 : -1+q^5*Q*V ≠ 0 := by convert w5 using 1 <;> ring
  have vm5 : 1+ -(q^5*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v5
  have z6 : -1+q^6*Q*V ≠ 0 := by convert w6 using 1 <;> ring
  have vm6 : 1+ -(q^6*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v6
  have ul0 : 1-q*(Q) ≠ 0 := by convert u1 using 1 <;> ring
  have vl0 : 1-q^2*(Q)*V ≠ 0 := by convert v2 using 1 <;> ring
  have ul1 : 1-q*(q*Q) ≠ 0 := by convert u2 using 1 <;> ring
  have vl1 : 1-q^2*(q*Q)*V ≠ 0 := by convert v3 using 1 <;> ring
  have ul2 : 1-q*(q^2*Q) ≠ 0 := by convert u3 using 1 <;> ring
  have vl2 : 1-q^2*(q^2*Q)*V ≠ 0 := by convert v4 using 1 <;> ring
  have ul3 : 1-q*(q^3*Q) ≠ 0 := by convert u4 using 1 <;> ring
  have vl3 : 1-q^2*(q^3*Q)*V ≠ 0 := by convert v5 using 1 <;> ring
  have zl2 : -1+q^2*Q*(q*V) ≠ 0 := by convert z3 using 1 <;> ring
  have zl3 : -1+q^3*Q*(q*V) ≠ 0 := by convert z4 using 1 <;> ring
  have zl4 : -1+q^4*Q*(q*V) ≠ 0 := by convert z5 using 1 <;> ring
  have zl5 : -1+q^5*Q*(q*V) ≠ 0 := by convert z6 using 1 <;> ring
  try simp only [rho_closed q Q V hq hQ]
  simp only [a0, a1, a2, a3, a4, b0, b1, r0, r1, r2, r3, r4, backward, alpha, beta, A52Proof1.f0, A52Proof1.f1, A52Proof1.f2, A52Proof1.f3, A52Proof1.f4, A52Proof1.nf0_0, A52Proof1.nf0_1, A52Proof1.nf0_2, A52Proof1.nf0_3, A52Proof1.nf0_4, A52Proof1.nf0_5, A52Proof1.nf0_6, A52Proof1.nf0_7, A52Proof1.nf0_8, A52Proof1.nf0_9, A52Proof1.nf0_10, A52Proof1.n0, A52Proof1.d0]
  try simp only [div_div,div_one, ← mul_div_mul_comm, div_mul_eq_mul_div, ← mul_div_assoc, ← neg_div]
  apply (div_eq_div_iff ?_ ?_).2
  all_goals first | (simp_all [mul_ne_zero_iff,sub_eq_add_neg,add_comm]; done) | ring
theorem normalize1_1 (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) (hV : V ≠ 0)
    (hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*Q*V ≠ 0) :
    rho q Q V*b1 q Q (q*V)*alpha q V = A52Proof1.n1 q Q V / A52Proof1.d1 q Q V := by
  have u1 := hu 1 (by omega) (by omega)
  have u2 := hu 2 (by omega) (by omega)
  have u3 := hu 3 (by omega) (by omega)
  have u4 := hu 4 (by omega) (by omega)
  have v2 := hv 2 (by omega) (by omega)
  have v3 := hv 3 (by omega) (by omega)
  have v4 := hv 4 (by omega) (by omega)
  have v5 := hv 5 (by omega) (by omega)
  have v6 := hv 6 (by omega) (by omega)
  have w2 : q^2*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v2))
  have w3 : q^3*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v3))
  have w4 : q^4*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v4))
  have w5 : q^5*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v5))
  have w6 : q^6*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v6))
  simp only [pow_one] at u1
  have z2 : -1+q^2*Q*V ≠ 0 := by convert w2 using 1 <;> ring
  have vm2 : 1+ -(q^2*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v2
  have z3 : -1+q^3*Q*V ≠ 0 := by convert w3 using 1 <;> ring
  have vm3 : 1+ -(q^3*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v3
  have z4 : -1+q^4*Q*V ≠ 0 := by convert w4 using 1 <;> ring
  have vm4 : 1+ -(q^4*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v4
  have z5 : -1+q^5*Q*V ≠ 0 := by convert w5 using 1 <;> ring
  have vm5 : 1+ -(q^5*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v5
  have z6 : -1+q^6*Q*V ≠ 0 := by convert w6 using 1 <;> ring
  have vm6 : 1+ -(q^6*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v6
  have ul0 : 1-q*(Q) ≠ 0 := by convert u1 using 1 <;> ring
  have vl0 : 1-q^2*(Q)*V ≠ 0 := by convert v2 using 1 <;> ring
  have ul1 : 1-q*(q*Q) ≠ 0 := by convert u2 using 1 <;> ring
  have vl1 : 1-q^2*(q*Q)*V ≠ 0 := by convert v3 using 1 <;> ring
  have ul2 : 1-q*(q^2*Q) ≠ 0 := by convert u3 using 1 <;> ring
  have vl2 : 1-q^2*(q^2*Q)*V ≠ 0 := by convert v4 using 1 <;> ring
  have ul3 : 1-q*(q^3*Q) ≠ 0 := by convert u4 using 1 <;> ring
  have vl3 : 1-q^2*(q^3*Q)*V ≠ 0 := by convert v5 using 1 <;> ring
  have zl2 : -1+q^2*Q*(q*V) ≠ 0 := by convert z3 using 1 <;> ring
  have zl3 : -1+q^3*Q*(q*V) ≠ 0 := by convert z4 using 1 <;> ring
  have zl4 : -1+q^4*Q*(q*V) ≠ 0 := by convert z5 using 1 <;> ring
  have zl5 : -1+q^5*Q*(q*V) ≠ 0 := by convert z6 using 1 <;> ring
  try simp only [rho_closed q Q V hq hQ]
  simp only [a0, a1, a2, a3, a4, b0, b1, r0, r1, r2, r3, r4, backward, alpha, beta, A52Proof1.f0, A52Proof1.f1, A52Proof1.f2, A52Proof1.f3, A52Proof1.f4, A52Proof1.nf1_0, A52Proof1.nf1_1, A52Proof1.nf1_2, A52Proof1.nf1_3, A52Proof1.nf1_4, A52Proof1.nf1_5, A52Proof1.nf1_6, A52Proof1.nf1_7, A52Proof1.nf1_8, A52Proof1.nf1_9, A52Proof1.nf1_10, A52Proof1.nf1_11, A52Proof1.nf1_12, A52Proof1.n1, A52Proof1.d1]
  try simp only [div_div,div_one, ← mul_div_mul_comm, div_mul_eq_mul_div, ← mul_div_assoc, ← neg_div]
  apply (div_eq_div_iff ?_ ?_).2
  all_goals first | (simp_all [mul_ne_zero_iff,sub_eq_add_neg,add_comm]; done) | ring
theorem normalize1_2 (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) (hV : V ≠ 0)
    (hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*Q*V ≠ 0) :
    -b1 q Q V = A52Proof1.n2 q Q V / A52Proof1.d2 q Q V := by
  have u1 := hu 1 (by omega) (by omega)
  have u2 := hu 2 (by omega) (by omega)
  have u3 := hu 3 (by omega) (by omega)
  have u4 := hu 4 (by omega) (by omega)
  have v2 := hv 2 (by omega) (by omega)
  have v3 := hv 3 (by omega) (by omega)
  have v4 := hv 4 (by omega) (by omega)
  have v5 := hv 5 (by omega) (by omega)
  have v6 := hv 6 (by omega) (by omega)
  have w2 : q^2*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v2))
  have w3 : q^3*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v3))
  have w4 : q^4*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v4))
  have w5 : q^5*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v5))
  have w6 : q^6*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v6))
  simp only [pow_one] at u1
  have z2 : -1+q^2*Q*V ≠ 0 := by convert w2 using 1 <;> ring
  have vm2 : 1+ -(q^2*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v2
  have z3 : -1+q^3*Q*V ≠ 0 := by convert w3 using 1 <;> ring
  have vm3 : 1+ -(q^3*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v3
  have z4 : -1+q^4*Q*V ≠ 0 := by convert w4 using 1 <;> ring
  have vm4 : 1+ -(q^4*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v4
  have z5 : -1+q^5*Q*V ≠ 0 := by convert w5 using 1 <;> ring
  have vm5 : 1+ -(q^5*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v5
  have z6 : -1+q^6*Q*V ≠ 0 := by convert w6 using 1 <;> ring
  have vm6 : 1+ -(q^6*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v6
  have ul0 : 1-q*(Q) ≠ 0 := by convert u1 using 1 <;> ring
  have vl0 : 1-q^2*(Q)*V ≠ 0 := by convert v2 using 1 <;> ring
  have ul1 : 1-q*(q*Q) ≠ 0 := by convert u2 using 1 <;> ring
  have vl1 : 1-q^2*(q*Q)*V ≠ 0 := by convert v3 using 1 <;> ring
  have ul2 : 1-q*(q^2*Q) ≠ 0 := by convert u3 using 1 <;> ring
  have vl2 : 1-q^2*(q^2*Q)*V ≠ 0 := by convert v4 using 1 <;> ring
  have ul3 : 1-q*(q^3*Q) ≠ 0 := by convert u4 using 1 <;> ring
  have vl3 : 1-q^2*(q^3*Q)*V ≠ 0 := by convert v5 using 1 <;> ring
  have zl2 : -1+q^2*Q*(q*V) ≠ 0 := by convert z3 using 1 <;> ring
  have zl3 : -1+q^3*Q*(q*V) ≠ 0 := by convert z4 using 1 <;> ring
  have zl4 : -1+q^4*Q*(q*V) ≠ 0 := by convert z5 using 1 <;> ring
  have zl5 : -1+q^5*Q*(q*V) ≠ 0 := by convert z6 using 1 <;> ring
  try simp only [rho_closed q Q V hq hQ]
  simp only [a0, a1, a2, a3, a4, b0, b1, r0, r1, r2, r3, r4, backward, alpha, beta, A52Proof1.f0, A52Proof1.f1, A52Proof1.f2, A52Proof1.f3, A52Proof1.f4, A52Proof1.nf2_0, A52Proof1.nf2_1, A52Proof1.nf2_2, A52Proof1.nf2_3, A52Proof1.nf2_4, A52Proof1.nf2_5, A52Proof1.nf2_6, A52Proof1.nf2_7, A52Proof1.nf2_8, A52Proof1.nf2_9, A52Proof1.nf2_10, A52Proof1.nf2_11, A52Proof1.nf2_12, A52Proof1.n2, A52Proof1.d2]
  try simp only [div_div,div_one, ← mul_div_mul_comm, div_mul_eq_mul_div, ← mul_div_assoc, ← neg_div]
  apply (div_eq_div_iff ?_ ?_).2
  all_goals first | (simp_all [mul_ne_zero_iff,sub_eq_add_neg,add_comm]; done) | ring
theorem coordinate1 (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) (hV : V ≠ 0)
    (hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*Q*V ≠ 0) :
    rho q Q V*b0 q Q (q*V)+rho q Q V*b1 q Q (q*V)*alpha q V-b1 q Q V = 0 := by
  have u1 := hu 1 (by omega) (by omega)
  have u2 := hu 2 (by omega) (by omega)
  have u3 := hu 3 (by omega) (by omega)
  have u4 := hu 4 (by omega) (by omega)
  have v2 := hv 2 (by omega) (by omega)
  have v3 := hv 3 (by omega) (by omega)
  have v4 := hv 4 (by omega) (by omega)
  have v5 := hv 5 (by omega) (by omega)
  have v6 := hv 6 (by omega) (by omega)
  have w2 : q^2*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v2))
  have w3 : q^3*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v3))
  have w4 : q^4*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v4))
  have w5 : q^5*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v5))
  have w6 : q^6*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v6))
  simp only [pow_one] at u1
  have z2 : -1+q^2*Q*V ≠ 0 := by convert w2 using 1 <;> ring
  have vm2 : 1+ -(q^2*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v2
  have z3 : -1+q^3*Q*V ≠ 0 := by convert w3 using 1 <;> ring
  have vm3 : 1+ -(q^3*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v3
  have z4 : -1+q^4*Q*V ≠ 0 := by convert w4 using 1 <;> ring
  have vm4 : 1+ -(q^4*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v4
  have z5 : -1+q^5*Q*V ≠ 0 := by convert w5 using 1 <;> ring
  have vm5 : 1+ -(q^5*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v5
  have z6 : -1+q^6*Q*V ≠ 0 := by convert w6 using 1 <;> ring
  have vm6 : 1+ -(q^6*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v6
  have ul0 : 1-q*(Q) ≠ 0 := by convert u1 using 1 <;> ring
  have vl0 : 1-q^2*(Q)*V ≠ 0 := by convert v2 using 1 <;> ring
  have ul1 : 1-q*(q*Q) ≠ 0 := by convert u2 using 1 <;> ring
  have vl1 : 1-q^2*(q*Q)*V ≠ 0 := by convert v3 using 1 <;> ring
  have ul2 : 1-q*(q^2*Q) ≠ 0 := by convert u3 using 1 <;> ring
  have vl2 : 1-q^2*(q^2*Q)*V ≠ 0 := by convert v4 using 1 <;> ring
  have ul3 : 1-q*(q^3*Q) ≠ 0 := by convert u4 using 1 <;> ring
  have vl3 : 1-q^2*(q^3*Q)*V ≠ 0 := by convert v5 using 1 <;> ring
  have zl2 : -1+q^2*Q*(q*V) ≠ 0 := by convert z3 using 1 <;> ring
  have zl3 : -1+q^3*Q*(q*V) ≠ 0 := by convert z4 using 1 <;> ring
  have zl4 : -1+q^4*Q*(q*V) ≠ 0 := by convert z5 using 1 <;> ring
  have zl5 : -1+q^5*Q*(q*V) ≠ 0 := by convert z6 using 1 <;> ring
  have d0 : A52Proof1.d0 q Q V ≠ 0 := by
    simp [A52Proof1.d0, A52Proof1.f0, A52Proof1.f1, A52Proof1.f2, A52Proof1.f3, A52Proof1.f4,hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]
  have d1 : A52Proof1.d1 q Q V ≠ 0 := by
    simp [A52Proof1.d1, A52Proof1.f0, A52Proof1.f1, A52Proof1.f2, A52Proof1.f3, A52Proof1.f4,hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]
  have d2 : A52Proof1.d2 q Q V ≠ 0 := by
    simp [A52Proof1.d2, A52Proof1.f0, A52Proof1.f1, A52Proof1.f2, A52Proof1.f3, A52Proof1.f4,hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]
  have dc : A52Proof1.common q Q V ≠ 0 := by
    simp [A52Proof1.common, A52Proof1.f0, A52Proof1.f1, A52Proof1.f2, A52Proof1.f3, A52Proof1.f4,hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]
  have hz := A52Proof1.algebra q Q V d0 d1 d2 dc
  rw [← normalize1_0 q Q V hq hQ hV hu hv, ← normalize1_1 q Q V hq hQ hV hu hv, ← normalize1_2 q Q V hq hQ hV hu hv] at hz
  linear_combination hz
theorem bottom (q Q : K) (hq : q ≠ 0) (hQ : Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 5 → 1-q^s*Q ≠ 0) :
    b0 q Q 1+b1 q Q 1*(1+q^2) = 0 := by
  have hp : ((((((1 : K) * (1 : K) + (1 : K) * q * (1 : K)) + ((-2 : K) * q * (1 : K)^2 + ((-1 : K) * q^2 * (1 : K)^2 + (2 : K) * q^2 * (1 : K)^3))) + (((-1 : K) * q^2 * Q * (1 : K)^2 + ((-1 : K) * q^3 * (1 : K)^4 + (-1 : K) * q^3 * Q * (1 : K)^2)) + ((2 : K) * q^3 * Q * (1 : K)^3 + ((-1 : K) * q^4 * Q + (1 : K) * q^4 * Q * (1 : K)^3)))) + ((((-2 : K) * q^4 * Q * (1 : K)^4 + ((1 : K) * q^5 * Q * (1 : K) + (1 : K) * q^5 * Q * (1 : K)^5)) + ((1 : K) * q^6 * Q * (1 : K) + ((-2 : K) * q^6 * Q * (1 : K)^2 + (1 : K) * q^6 * Q^2 * (1 : K)))) + (((1 : K) * q^7 * Q * (1 : K)^3 + ((1 : K) * q^7 * Q^2 * (1 : K) + (-2 : K) * q^7 * Q^2 * (1 : K)^2)) + ((-1 : K) * q^8 * Q^2 * (1 : K)^2 + ((2 : K) * q^8 * Q^2 * (1 : K)^3 + (-1 : K) * q^9 * Q^2 * (1 : K)^4)))))) = ((-1 : K) * ((((-1 : K) + (1 : K) * q)))^1 * ((((1 : K) + (1 : K) * q^2)))^1 * ((((-1 : K) + (1 : K) * q^2 * Q)))^1 * ((((-1 : K) + (1 : K) * q^4 * Q)))^1) := by ring
  have z2 := hv 2 (by omega) (by omega)
  have z3 := hv 3 (by omega) (by omega)
  have z4 := hv 4 (by omega) (by omega)
  have z5 := hv 5 (by omega) (by omega)
  have d2 : -1+q^2*Q ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using (neg_ne_zero.mpr z2)
  have d3 : -1+q^3*Q ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using (neg_ne_zero.mpr z3)
  have d4 : -1+q^4*Q ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using (neg_ne_zero.mpr z4)
  have d5 : -1+q^5*Q ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using (neg_ne_zero.mpr z5)
  simp only [b0,b1]
  rw [hp]
  simp only [one_mul,mul_one,one_pow,pow_one]
  rw [show (1 : K) + -1*q^4*Q = -(-1+q^4*Q) by ring]
  generalize hd2 : -1+q^2*Q = D2 at d2 ⊢
  generalize hd3 : -1+q^3*Q = D3 at d3 ⊢
  generalize hd4 : -1+q^4*Q = D4 at d4 ⊢
  generalize hd5 : -1+q^5*Q = D5 at d5 ⊢
  generalize ht0 : 1+q^2*Q = T0
  generalize ht1 : 1+q^3*Q = T1
  generalize ht2 : 1+q^4*Q = T2
  generalize ht3 : -1+q^3*Q^2 = T3
  generalize ht4 : -1+q^5*Q^2 = T4
  generalize ht5 : -1+q^7*Q^2 = T5
  generalize ht6 : -1+q^9*Q^2 = T6
  field_simp [d2,d3,d4,d5]
  <;> ring
#print axioms coordinate0
#print axioms coordinate1
#print axioms bottom
end
end JonesRec.Ore.Check.A52Data
