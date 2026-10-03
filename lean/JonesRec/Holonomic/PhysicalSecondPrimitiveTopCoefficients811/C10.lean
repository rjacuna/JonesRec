import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.P13
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.P14
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.P15
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Guards
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.C10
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
  -- Factor polynomial49 is an original primitive/terminal factor.
theorem common_denominator_ne (v N Z : K) (h : Regular v N Z) : poly439 v N 1 Z≠0 := by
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
  have hfactor49 : poly49 v N 1 Z≠0 := by
    simpa [poly49,poly49part0,PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom2,PhysicalSecondPrimitiveTopQuotients811.Data.atom2part0] using h.primitive.nonzero 2
  have he : poly439 v N 1 Z=commonProduct10 v N Z := by
    simp only [poly439,poly439part0,poly439part1,poly42,poly42part0,poly43,poly43part0,poly251,poly251part0,poly45,poly45part0,poly46,poly46part0,poly49,poly49part0,commonProduct10] <;> ring
  rw [he]
  unfold commonProduct10
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 hfactor42)) (pow_ne_zero 1 hfactor43)) (pow_ne_zero 1 hfactor251)) (pow_ne_zero 1 hfactor45)) (pow_ne_zero 2 hfactor46)) (pow_ne_zero 1 hfactor49)
theorem denominator0 (v N Z : K) : poly434 v N 1 Z*poly73 v N 1 Z=poly439 v N 1 Z := by
  simp only [poly434,poly434part0,poly434part1,poly73,poly73part0,poly439,poly439part0,poly439part1] <;> ring
theorem numerator0 (v N Z : K) : poly433 v N 1 Z*poly73 v N 1 Z=poly435 v N 1 Z := by
  simp only [poly433,poly433part0,poly73,poly73part0,poly435,poly435part0] <;> ring
theorem denominator1 (v N Z : K) : poly437 v N 1 Z*poly45 v N 1 Z=poly439 v N 1 Z := by
  simp only [poly437,poly437part0,poly437part1,poly45,poly45part0,poly439,poly439part0,poly439part1] <;> ring
theorem numerator1 (v N Z : K) : poly436 v N 1 Z*poly45 v N 1 Z=poly438 v N 1 Z := by
  simp only [poly436,poly436part0,poly45,poly45part0,poly438,poly438part0,poly438part1] <;> ring
theorem denominator2 (v N Z : K) : poly441 v N 1 Z*poly442 v N 1 Z=poly439 v N 1 Z := by
  simp only [poly441,poly441part0,poly442,poly442part0,poly439,poly439part0,poly439part1] <;> ring
theorem numerator2 (v N Z : K) : poly440 v N 1 Z*poly442 v N 1 Z=poly443 v N 1 Z := by
  simp only [poly440,poly440part0,poly442,poly442part0,poly443,poly443part0,poly443part1,poly443part2] <;> ring
theorem target_denominator (v N Z : K) : poly434 v N 1 Z*poly73 v N 1 Z=poly439 v N 1 Z := by
  simp only [poly434,poly434part0,poly434part1,poly73,poly73part0,poly439,poly439part0,poly439part1] <;> ring
theorem target_numerator (v N Z : K) : poly448 v N 1 Z*poly73 v N 1 Z=poly444 v N 1 Z := by
  simp only [poly448,poly448part0,poly448part1,poly73,poly73part0,poly444,poly444part0,poly444part1] <;> ring
theorem cleared_sum (v N Z : K) : poly435 v N 1 Z + poly438 v N 1 Z + poly443 v N 1 Z=poly444 v N 1 Z := by
  simp only [poly435,poly435part0,poly438,poly438part0,poly438part1,poly443,poly443part0,poly443part1,poly443part2,poly444,poly444part0,poly444part1] <;> ring
theorem reduced_sum (v N Z : K) (h : Regular v N Z) : productValue13 v N Z + productValue14 v N Z + productValue15 v N Z=targetValue10 v N Z := by
  have hD := common_denominator_ne v N Z h
  have e0 := FirstFluxCommonDenominator.fraction (poly433 v N 1 Z) (poly434 v N 1 Z) (poly73 v N 1 Z) (poly439 v N 1 Z) (P13.product_denominator_ne v N Z h) hD (denominator0 v N Z)
  rw [numerator0] at e0
  have e1 := FirstFluxCommonDenominator.fraction (poly436 v N 1 Z) (poly437 v N 1 Z) (poly45 v N 1 Z) (poly439 v N 1 Z) (P14.product_denominator_ne v N Z h) hD (denominator1 v N Z)
  rw [numerator1] at e1
  have e2 := FirstFluxCommonDenominator.fraction (poly440 v N 1 Z) (poly441 v N 1 Z) (poly442 v N 1 Z) (poly439 v N 1 Z) (P15.product_denominator_ne v N Z h) hD (denominator2 v N Z)
  rw [numerator2] at e2
  have hT : poly434 v N 1 Z≠0 := by
    intro hz
    have he := target_denominator v N Z
    rw [hz,zero_mul] at he
    exact hD he.symm
  have et := FirstFluxCommonDenominator.fraction (poly448 v N 1 Z) (poly434 v N 1 Z) (poly73 v N 1 Z) (poly439 v N 1 Z) hT hD (target_denominator v N Z)
  rw [target_numerator] at et
  simp only [productValue13,productValue14,productValue15,targetValue10]
  rw [e0,e1,e2,et]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms reduced_sum
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.C10
