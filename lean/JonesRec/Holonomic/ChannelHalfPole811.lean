import JonesRec.Holonomic.DominantExponentGuard
import JonesRec.Holonomic.ChannelFiniteBox811

/-! The new quotient's ghost pole X=1/2 is absent on the actual formal lattice.
This uses transcendence. QGeneric alone excludes roots of unity and does not
justify avoiding an arbitrary rational value such as 1/2. -/
namespace JonesRec.Holonomic.ChannelHalfPole811
open DominantExponentGuard
variable {K : Type*} [Field K] [Algebra ℚ K]

theorem factor_ne_zero (v : K) (hv : Transcendental ℚ v) (k : ℕ) :
    2*v^(2*k)-1 ≠ 0 := by
  cases k with
  | zero => norm_num
  | succ k =>
    have h := value_ne_zero v hv ((2,2),2) [((0,0),-1)] (by decide) k
    have hp : v^(2*(k+1)) = v^2*(v^k)^2 := by
      rw [show 2*(k+1) = 2+k*2 by omega, pow_add, pow_mul]
    rw [hp]
    simpa [value,sub_eq_add_neg,mul_assoc] using h

/-- The actual parameter is X², so the corresponding exponent in X is 4k. -/
theorem actual_factor_ne_zero (k : ℕ) :
    2*ChannelFiniteBox811.formalParameter^(2*k)-1 ≠ 0 := by
  cases k with
  | zero => norm_num
  | succ k =>
    have h := ratFunc_value_ne_zero ((4,4),2) [((0,0),-1)] (by decide) k
    change 2*(RatFunc.X^2)^(2*(k+1))-1 ≠ 0
    have hp : (RatFunc.X^2 : RatFunc ℚ)^(2*(k+1)) =
        RatFunc.X^4*(RatFunc.X^k)^4 := by
      rw [← pow_mul, show 2*(2*(k+1)) = 4+k*4 by omega, pow_add, pow_mul]
    rw [hp]
    simpa [value,sub_eq_add_neg,mul_assoc] using h

theorem actual_denominator_ne_zero (k : ℕ) :
    ChannelFiniteBox811.formalParameter^(2*k)-(1/2 : RatFunc ℚ) ≠ 0 := by
  intro h
  apply actual_factor_ne_zero k
  have he := sub_eq_zero.mp h
  rw [he]
  norm_num

#print axioms factor_ne_zero
#print axioms actual_factor_ne_zero
#print axioms actual_denominator_ne_zero
end JonesRec.Holonomic.ChannelHalfPole811
