import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.P6
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.P5
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Guards
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.C5
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Data
  -- Factor polynomial42 is an original primitive/terminal factor.
  -- Factor polynomial43 is an original primitive/terminal factor.
  -- Factor polynomial45 is an original primitive/terminal factor.
  -- Factor polynomial46 is an original primitive/terminal factor.
  -- Factor polynomial48 is an original primitive/terminal factor.
  -- Factor polynomial49 is an original primitive/terminal factor.
theorem common_denominator_ne (v N Z : K) (h : Regular v N Z) : poly163 v N 1 Z≠0 := by
  have hfactor42 : poly42 v N 1 Z≠0 := by
    simpa [poly42,poly42part0,PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom3,PhysicalSecondPrimitiveTopQuotients811.Data.atom3part0] using h.primitive.nonzero 3
  have hfactor43 : poly43 v N 1 Z≠0 := by
    simpa [poly43,poly43part0,PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom5,PhysicalSecondPrimitiveTopQuotients811.Data.atom5part0] using h.primitive.nonzero 5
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
  have he : poly163 v N 1 Z=commonProduct5 v N Z := by
    simp only [poly163,poly163part0,poly42,poly42part0,poly43,poly43part0,poly45,poly45part0,poly46,poly46part0,poly48,poly48part0,poly49,poly49part0,commonProduct5] <;> ring
  rw [he]
  unfold commonProduct5
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 hfactor42)) (pow_ne_zero 1 hfactor43)) (pow_ne_zero 1 hfactor45)) (pow_ne_zero 2 hfactor46)) (pow_ne_zero 8 hfactor48)) (pow_ne_zero 12 hfactor49)
theorem denominator0 (v N Z : K) : poly163 v N 1 Z*poly52 v N 1 Z=poly163 v N 1 Z := by
  simp only [poly163,poly163part0,poly52,poly52part0,poly163,poly163part0] <;> ring
theorem numerator0 (v N Z : K) : poly159 v N 1 Z*poly52 v N 1 Z=poly159 v N 1 Z := by
  simp only [poly159,poly159part0,poly159part1,poly52,poly52part0,poly159,poly159part0,poly159part1] <;> ring
theorem denominator1 (v N Z : K) : poly160 v N 1 Z*poly161 v N 1 Z=poly163 v N 1 Z := by
  simp only [poly160,poly160part0,poly161,poly161part0,poly163,poly163part0] <;> ring
theorem numerator1 (v N Z : K) : poly159 v N 1 Z*poly161 v N 1 Z=poly162 v N 1 Z := by
  simp only [poly159,poly159part0,poly159part1,poly161,poly161part0,poly162,poly162part0,poly162part1] <;> ring
theorem target_denominator (v N Z : K) : poly72 v N 1 Z*poly104 v N 1 Z=poly163 v N 1 Z := by
  simp only [poly72,poly72part0,poly104,poly104part0,poly163,poly163part0] <;> ring
theorem target_numerator (v N Z : K) : poly71 v N 1 Z*poly104 v N 1 Z=poly164 v N 1 Z := by
  simp only [poly71,poly71part0,poly71part1,poly104,poly104part0,poly164,poly164part0,poly164part1] <;> ring
theorem cleared_sum (v N Z : K) : poly159 v N 1 Z + poly162 v N 1 Z=poly164 v N 1 Z := by
  simp only [poly159,poly159part0,poly159part1,poly162,poly162part0,poly162part1,poly164,poly164part0,poly164part1] <;> ring
theorem reduced_sum (v N Z : K) (h : Regular v N Z) : productValue6 v N Z + productValue5 v N Z=targetValue5 v N Z := by
  have hD := common_denominator_ne v N Z h
  have e0 := FirstFluxCommonDenominator.fraction (poly159 v N 1 Z) (poly163 v N 1 Z) (poly52 v N 1 Z) (poly163 v N 1 Z) (P6.product_denominator_ne v N Z h) hD (denominator0 v N Z)
  rw [numerator0] at e0
  have e1 := FirstFluxCommonDenominator.fraction (poly159 v N 1 Z) (poly160 v N 1 Z) (poly161 v N 1 Z) (poly163 v N 1 Z) (P5.product_denominator_ne v N Z h) hD (denominator1 v N Z)
  rw [numerator1] at e1
  have hT : poly72 v N 1 Z≠0 := by
    intro hz
    have he := target_denominator v N Z
    rw [hz,zero_mul] at he
    exact hD he.symm
  have et := FirstFluxCommonDenominator.fraction (poly71 v N 1 Z) (poly72 v N 1 Z) (poly104 v N 1 Z) (poly163 v N 1 Z) hT hD (target_denominator v N Z)
  rw [target_numerator] at et
  simp only [productValue6,productValue5,targetValue5]
  rw [e0,e1,et]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms reduced_sum
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.C5
