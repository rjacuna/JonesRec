import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.P7
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.P8
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Guards
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.C6
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Data
  -- Factor polynomial42 is an original primitive/terminal factor.
  -- Factor polynomial43 is an original primitive/terminal factor.
  -- Factor polynomial251 is an original primitive/terminal factor.
  -- Factor polynomial45 is an original primitive/terminal factor.
  -- Factor polynomial46 is an original primitive/terminal factor.
  -- Factor polynomial48 is an original primitive/terminal factor.
  -- Factor polynomial49 is an original primitive/terminal factor.
theorem common_denominator_ne (v N Z : K) (h : Regular v N Z) : poly253 v N 1 Z≠0 := by
  have hfactor42 : poly42 v N 1 Z≠0 := by
    simpa [poly42,poly42part0,PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom3,PhysicalSecondPrimitiveTopQuotients811.Data.atom3part0] using h.primitive.nonzero 3
  have hfactor43 : poly43 v N 1 Z≠0 := by
    simpa [poly43,poly43part0,PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom5,PhysicalSecondPrimitiveTopQuotients811.Data.atom5part0] using h.primitive.nonzero 5
  have hfactor251 : poly251 v N 1 Z≠0 := by
    have hh := h.terminal.nonzero 7 (by decide)
    rw [TerminalFirstGuards811.factor_binding] at hh
    simpa [poly251,poly251part0,sub_eq_add_neg,add_assoc] using hh
  have hfactor45 : poly45 v N 1 Z≠0 := by
    have hh := h.terminal.nonzero 3 (by decide)
    rw [TerminalFirstGuards811.factor_binding] at hh
    simpa [poly45,poly45part0,sub_eq_add_neg,add_assoc] using hh
  have hfactor46 : poly46 v N 1 Z≠0 := by
    simpa [poly46,poly46part0,PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom4,PhysicalSecondPrimitiveTopQuotients811.Data.atom4part0] using h.primitive.nonzero 4
  have hfactor48 : poly48 v N 1 Z≠0 := by
    simpa [poly48,poly48part0,PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom1,PhysicalSecondPrimitiveTopQuotients811.Data.atom1part0] using h.primitive.nonzero 1
  have hfactor49 : poly49 v N 1 Z≠0 := by
    simpa [poly49,poly49part0,PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom2,PhysicalSecondPrimitiveTopQuotients811.Data.atom2part0] using h.primitive.nonzero 2
  have he : poly253 v N 1 Z=commonProduct6 v N Z := by
    simp only [poly253,poly253part0,poly253part1,poly42,poly42part0,poly43,poly43part0,poly251,poly251part0,poly45,poly45part0,poly46,poly46part0,poly48,poly48part0,poly49,poly49part0,commonProduct6] <;> ring
  rw [he]
  unfold commonProduct6
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 hfactor42)) (pow_ne_zero 1 hfactor43)) (pow_ne_zero 1 hfactor251)) (pow_ne_zero 1 hfactor45)) (pow_ne_zero 1 hfactor46)) (pow_ne_zero 6 hfactor48)) (pow_ne_zero 10 hfactor49)
theorem denominator0 (v N Z : K) : poly253 v N 1 Z*poly52 v N 1 Z=poly253 v N 1 Z := by
  simp only [poly253,poly253part0,poly253part1,poly52,poly52part0,poly253,poly253part0,poly253part1] <;> ring
theorem numerator0 (v N Z : K) : poly252 v N 1 Z*poly52 v N 1 Z=poly252 v N 1 Z := by
  simp only [poly252,poly252part0,poly252part1,poly52,poly52part0,poly252,poly252part0,poly252part1] <;> ring
theorem denominator1 (v N Z : K) : poly255 v N 1 Z*poly161 v N 1 Z=poly253 v N 1 Z := by
  simp only [poly255,poly255part0,poly161,poly161part0,poly253,poly253part0,poly253part1] <;> ring
theorem numerator1 (v N Z : K) : poly254 v N 1 Z*poly161 v N 1 Z=poly256 v N 1 Z := by
  simp only [poly254,poly254part0,poly254part1,poly161,poly161part0,poly256,poly256part0,poly256part1,poly256part2] <;> ring
theorem target_denominator (v N Z : K) : poly446 v N 1 Z*poly447 v N 1 Z=poly253 v N 1 Z := by
  simp only [poly446,poly446part0,poly446part1,poly447,poly447part0,poly253,poly253part0,poly253part1] <;> ring
theorem target_numerator (v N Z : K) : poly445 v N 1 Z*poly447 v N 1 Z=poly260 v N 1 Z := by
  simp only [poly445,poly445part0,poly447,poly447part0,poly260,poly260part0] <;> ring
theorem cleared_sum (v N Z : K) : poly252 v N 1 Z + poly256 v N 1 Z=poly260 v N 1 Z := by
  simp only [poly252,poly252part0,poly252part1,poly256,poly256part0,poly256part1,poly256part2,poly260,poly260part0] <;> ring
theorem reduced_sum (v N Z : K) (h : Regular v N Z) : productValue7 v N Z + productValue8 v N Z=targetValue6 v N Z := by
  have hD := common_denominator_ne v N Z h
  have e0 := FirstFluxCommonDenominator.fraction (poly252 v N 1 Z) (poly253 v N 1 Z) (poly52 v N 1 Z) (poly253 v N 1 Z) (P7.product_denominator_ne v N Z h) hD (denominator0 v N Z)
  rw [numerator0] at e0
  have e1 := FirstFluxCommonDenominator.fraction (poly254 v N 1 Z) (poly255 v N 1 Z) (poly161 v N 1 Z) (poly253 v N 1 Z) (P8.product_denominator_ne v N Z h) hD (denominator1 v N Z)
  rw [numerator1] at e1
  have hT : poly446 v N 1 Z≠0 := by
    intro hz
    have he := target_denominator v N Z
    rw [hz,zero_mul] at he
    exact hD he.symm
  have et := FirstFluxCommonDenominator.fraction (poly445 v N 1 Z) (poly446 v N 1 Z) (poly447 v N 1 Z) (poly253 v N 1 Z) hT hD (target_denominator v N Z)
  rw [target_numerator] at et
  simp only [productValue7,productValue8,targetValue6]
  rw [e0,e1,et]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms reduced_sum
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.C6
