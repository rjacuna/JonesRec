import JonesRec.Skein.K811RawPeripheralOreRewrite
import JonesRec.Skein.PeripheralRaisingClearing

/-! Reversible exact left clearing of the stored raw13 Laurent operator.
This is an algebraic zero equivalence, not a knot annihilation theorem. -/
namespace JonesRec.Skein.PeripheralOreRewrite
open SkewMonoidAlgebra Multiplicative
noncomputable section
variable {R : Type*} [Field R] [MulSemiringAction (Multiplicative ℤ) R]

theorem C_mul_zero_iff (a : R) (ha : a ≠ 0) (P : LaurentOre R) :
    C a * P = 0 ↔ P = 0 := by
  constructor
  · intro h
    ext i
    have hc := congrArg (fun Q : LaurentOre R => Q.coeff i) h
    change (single (1 : Multiplicative ℤ) a * P).coeff i = 0 at hc
    rw [coeff_single_one_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_left ha
  · rintro rfl
    exact mul_zero _
end
end JonesRec.Skein.PeripheralOreRewrite

namespace JonesRec.Skein.K811RawPeripheralOreRewrite
open JonesRec.Ore PeripheralOreRewrite PeripheralQOre JonesRec.TLC
noncomputable section

theorem formal_t_ne_zero : t (RatFunc.X^2 : RatFunc ℚ) ≠ 0 := by
  have h := h4_of_qint (RatFunc.X : RatFunc ℚ)
    (Recon.Specialise.qint_X_ne (K := ℚ) 1 (by omega))
  have he : (RatFunc.X : RatFunc ℚ)^2 - ((RatFunc.X : RatFunc ℚ)^2)⁻¹ ≠ 0 := by
    simpa only [zpow_neg,zpow_ofNat] using h
  have hm := (map_ne_zero (algebraMap (RatFunc ℚ) (QRat (RatFunc ℚ) (RatFunc.X^2)))).mpr he
  simpa only [t,V,map_sub,map_inv₀] using hm

theorem formal_raw13_clearing_ne_zero :
    clearing (t (RatFunc.X^2 : RatFunc ℚ)) (Z (RatFunc.X^2 : RatFunc ℚ)) 13 ≠ 0 := by
  unfold clearing
  apply mul_ne_zero (pow_ne_zero 13 formal_t_ne_zero)
  exact Finset.prod_ne_zero_iff.mpr (fun j _ =>
    Z_ne_zero _ (pow_ne_zero 2 RatFunc.X_ne_zero) j)

/-- Zero can be checked on either exact algebraic target, with no lost
formal meridian information. Neither side is asserted to be zero. -/
theorem formal_raw13_zero_iff :
    rawUnreduced (RatFunc.X^2 : RatFunc ℚ) = 0 ↔
      rawRaisingTarget (RatFunc.X^2 : RatFunc ℚ) = 0 := by
  rw [← formal_stored_raw13_left_rewrite]
  exact (C_mul_zero_iff _ formal_raw13_clearing_ne_zero _).symm

#print axioms C_mul_zero_iff
#print axioms formal_t_ne_zero
#print axioms formal_raw13_clearing_ne_zero
#print axioms formal_raw13_zero_iff
end
end JonesRec.Skein.K811RawPeripheralOreRewrite
