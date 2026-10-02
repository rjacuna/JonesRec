import JonesRec.Ore.HabiroTerm
import JonesRec.Ore.Check.Ann.TwistInner

/-! Total outer kernel for the 5_2 compact-source pilot.
All shift and support statements include moving-boundary lattice points.
No Jones annihilator or residual recurrence is an input. -/
namespace JonesRec.Ore.Check.TwistKernel
open JonesRec.Ore
variable {K : Type*} [Field K] (q : K)

/-- The twist prefactor, defined without a triangular exponent division. -/
def weight : ℕ → K
  | 0 => 1
  | k+1 => -q^(k+2)*weight k

def kernel (n k : ℕ) : K := HabiroTerm.term q (q^(n+1)) k * weight q k

def source (n : ℕ) : K := ∑ k ∈ Finset.range (n+1), kernel q n k * TwistInner.inner q k

def backward (Q V : K) : K :=
  (V-q*Q)*(1-q^2*Q)/((1-q*Q)*(1-q^2*Q*V))
def ratio (Q V : K) : K := q*(1-q^2*Q*V)*(1-V/Q)

@[simp] theorem kernel_zero (n : ℕ) : kernel q n 0 = 1 := by
  simp [kernel,weight]

/-- Vanishing above the source's finite upper limit. -/
theorem support (n k : ℕ) (hk : n+1 ≤ k) : kernel q n k = 0 := by
  simp [kernel, HabiroTerm.term_support (n+1) k (by omega) hk]

/-- One color shift, with no division by a possibly zero summand. -/
theorem color_cleared (hq : q ≠ 0) (n k : ℕ) :
    (q^k-q*q^n)*(1-q^2*q^n)*kernel q (n+1) k =
      (1-q*q^n)*(1-q^2*q^n*q^k)*kernel q n k := by
  have h := HabiroTerm.term_shift_cleared hq (pow_ne_zero (n+1) hq) k
  have e : q^(n+1+1) = q*q^(n+1) := by rw [pow_succ]; ring
  have ex : q^(n+1) = q*q^n := by rw [pow_succ]; ring
  rw [ex] at h
  unfold kernel
  rw [e,ex]
  have ek : q^(k+1) = q*q^k := by rw [pow_succ]; ring
  rw [ek] at h
  linear_combination weight q k * h

/-- Backward relative weights are regular for formal q, even when the
lower-color summand is zero at its moving boundary. -/
theorem color_backward (hq : q ≠ 0) (hn : ∀ m : ℕ, 0 < m → q^m ≠ 1) (n k : ℕ) :
    kernel q n k = backward q (q^n) (q^k) * kernel q (n+1) k := by
  have h := color_cleared q hq n k
  have h1 : 1-q*q^n ≠ 0 := by
    rw [show q*q^n = q^(n+1) by rw [pow_succ]; ring]
    exact sub_ne_zero.mpr (Ne.symm (hn (n+1) (by omega)))
  have h2 : 1-q^2*q^n*q^k ≠ 0 := by
    rw [show q^2*q^n*q^k = q^(2+n+k) by rw [pow_add,pow_add]]
    exact sub_ne_zero.mpr (Ne.symm (hn (2+n+k) (by omega)))
  unfold backward
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (mul_ne_zero h1 h2)).2
  linear_combination -h

/-- Summation shift. This is an identity of total products at every index. -/
theorem step (hq : q ≠ 0) (n k : ℕ) :
    kernel q n (k+1) = ratio q (q^n) (q^k)*kernel q n k := by
  have h := HabiroTerm.term_step hq (pow_ne_zero (n+1) hq) k
  simp only [kernel,weight,h]
  unfold ratio
  have hQ : q^n ≠ 0 := pow_ne_zero n hq
  have hqk : q^(k+1) ≠ 0 := pow_ne_zero (k+1) hq
  have ex : q^(n+1) = q*q^n := by rw [pow_succ]; ring
  have ek : q^(k+1) = q*q^k := by rw [pow_succ]; ring
  have ek2 : q^(k+2) = q^2*q^k := by rw [show k+2 = 2+k by omega,pow_add]
  rw [ex,ek,ek2]
  field_simp
  <;> ring

/-- Every color shift can use a common summation bound. -/
theorem source_extend (n b : ℕ) (hb : n+1 ≤ b) :
    source q n = ∑ k ∈ Finset.range b, kernel q n k * TwistInner.inner q k := by
  unfold source
  apply Finset.sum_subset (Finset.range_mono hb)
  intro k hk hk'
  have hn : n+1 ≤ k := by simpa using hk'
  rw [support q n k hn,zero_mul]

#print axioms color_backward
#print axioms step
#print axioms source_extend
end JonesRec.Ore.Check.TwistKernel
