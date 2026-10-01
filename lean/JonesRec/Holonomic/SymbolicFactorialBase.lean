import JonesRec.Holonomic.PlatSymbolic
import JonesRec.Holonomic.HabiroKernel

namespace JonesRec.Holonomic.PlatSymbolic

theorem parameter_power_generic (M : ℕ) (hM : 0 < M) :
    Ore.QGeneric ((RatFunc.X : RatFunc ℚ)^M) := by
  constructor
  · exact pow_ne_zero M RatFunc.X_ne_zero
  · intro n hn he
    exact Ore.QGeneric.pow_ne_one (q := (RatFunc.X : RatFunc ℚ))
      (M*n) (Nat.mul_ne_zero (Nat.ne_of_gt hM) hn) (by simpa only [pow_mul] using he)

theorem factorial_parameter_generic :
    Ore.QGeneric (((RatFunc.X : RatFunc ℚ)^2)^2) := by
  simpa only [← pow_mul] using parameter_power_generic 4 (by decide)

theorem factorial_parameter_unit_ne_zero :
    (RatFunc.X : RatFunc ℚ)^2-((RatFunc.X : RatFunc ℚ)^2)⁻¹ ≠ 0 := by
  letI := factorial_parameter_generic
  exact HabiroKernel.quantum_unit_ne_zero _

theorem factorial_qn_int_ne_zero (m : ℤ) (hm : 0 ≤ m) :
    QSeries.qn ((RatFunc.X : RatFunc ℚ)^2) (m+1) ≠ 0 := by
  letI := factorial_parameter_generic
  exact HabiroKernel.qn_int_succ_ne_zero _ m hm

theorem factorial_qn_nat_ne_zero (m : ℕ) :
    QSeries.qn ((RatFunc.X : RatFunc ℚ)^2) (m+1) ≠ 0 := by
  simpa only [Nat.cast_add,Nat.cast_one] using
    factorial_qn_int_ne_zero (m:ℤ) (by omega)

end JonesRec.Holonomic.PlatSymbolic

#print axioms JonesRec.Holonomic.PlatSymbolic.factorial_qn_int_ne_zero
