import JonesRec.Holonomic.FirstFluxCommonDenominator
import Mathlib.Tactic.FieldSimp

/-! Reduced rational-DAG steps. Nonvanishing comes from original denominators;
the final common denominator is never used to justify original evaluation. -/
namespace JonesRec.Holonomic.PhysicalSecondLocalRational
variable {K : Type*} [Field K]

theorem reduce_fraction (rawN rawD redN redD q : K) (hraw : rawD ≠ 0)
    (hn : rawN = redN*q) (hd : rawD = redD*q) :
    rawN/rawD = redN/redD ∧ redD ≠ 0 := by
  have hr : redD ≠ 0 := by
    intro h
    apply hraw
    rw [hd,h,zero_mul]
  refine ⟨?_,hr⟩
  apply (div_eq_div_iff hraw hr).mpr
  rw [hn,hd]
  ring

theorem multiply_reduced (a b c d redN redD q : K) (hb : b ≠ 0) (hd : d ≠ 0)
    (hn : a*c = redN*q) (hden : b*d = redD*q) :
    (a/b)*(c/d) = redN/redD ∧ redD ≠ 0 := by
  rw [div_mul_div_comm]
  exact reduce_fraction _ _ _ _ _ (mul_ne_zero hb hd) hn hden

theorem add_reduced (a b c d redN redD q : K) (hb : b ≠ 0) (hd : d ≠ 0)
    (hn : a*d+c*b = redN*q) (hden : b*d = redD*q) :
    a/b+c/d = redN/redD ∧ redD ≠ 0 := by
  have he : a/b+c/d = (a*d+c*b)/(b*d) := by
    field_simp [hb,hd] <;> ring
  rw [he]
  exact reduce_fraction _ _ _ _ _ (mul_ne_zero hb hd) hn hden

theorem divide_reduced (a b c d redN redD q : K) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hn : a*d = redN*q) (hden : b*c = redD*q) :
    (a/b)/(c/d) = redN/redD ∧ redD ≠ 0 := by
  have he : (a/b)/(c/d) = (a*d)/(b*c) := by
    field_simp [hb,hc,hd] <;> ring
  rw [he]
  exact reduce_fraction _ _ _ _ _ (mul_ne_zero hb hc) hn hden

#print axioms reduce_fraction
#print axioms multiply_reduced
#print axioms add_reduced
#print axioms divide_reduced
end JonesRec.Holonomic.PhysicalSecondLocalRational
