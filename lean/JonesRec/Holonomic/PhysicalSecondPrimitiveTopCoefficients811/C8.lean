import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.P11
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.P12
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Guards
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.C8
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Data
  -- Factor polynomial42 is an original primitive/terminal factor.
  -- Factor polynomial43 is an original primitive/terminal factor.
  -- Factor polynomial46 is an original primitive/terminal factor.
  -- Factor polynomial48 is an original primitive/terminal factor.
  -- Factor polynomial49 is an original primitive/terminal factor.
theorem common_denominator_ne (v N Z : K) (h : Regular v N Z) : poly113 v N 1 Z≠0 := by
  have hfactor42 : poly42 v N 1 Z≠0 := by
    simpa [poly42,poly42part0,PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom3,PhysicalSecondPrimitiveTopQuotients811.Data.atom3part0] using h.primitive.nonzero 3
  have hfactor43 : poly43 v N 1 Z≠0 := by
    simpa [poly43,poly43part0,PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom5,PhysicalSecondPrimitiveTopQuotients811.Data.atom5part0] using h.primitive.nonzero 5
  have hfactor46 : poly46 v N 1 Z≠0 := by
    simpa [poly46,poly46part0,PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom4,PhysicalSecondPrimitiveTopQuotients811.Data.atom4part0] using h.primitive.nonzero 4
  have hfactor48 : poly48 v N 1 Z≠0 := by
    simpa [poly48,poly48part0,PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom1,PhysicalSecondPrimitiveTopQuotients811.Data.atom1part0] using h.primitive.nonzero 1
  have hfactor49 : poly49 v N 1 Z≠0 := by
    simpa [poly49,poly49part0,PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom2,PhysicalSecondPrimitiveTopQuotients811.Data.atom2part0] using h.primitive.nonzero 2
  have he : poly113 v N 1 Z=commonProduct8 v N Z := by
    simp only [poly113,poly113part0,poly42,poly42part0,poly43,poly43part0,poly46,poly46part0,poly48,poly48part0,poly49,poly49part0,commonProduct8] <;> ring
  rw [he]
  unfold commonProduct8
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 hfactor42)) (pow_ne_zero 1 hfactor43)) (pow_ne_zero 2 hfactor46)) (pow_ne_zero 4 hfactor48)) (pow_ne_zero 6 hfactor49)
theorem denominator0 (v N Z : K) : poly111 v N 1 Z*poly73 v N 1 Z=poly113 v N 1 Z := by
  simp only [poly111,poly111part0,poly73,poly73part0,poly113,poly113part0] <;> ring
theorem numerator0 (v N Z : K) : poly110 v N 1 Z*poly73 v N 1 Z=poly112 v N 1 Z := by
  simp only [poly110,poly110part0,poly73,poly73part0,poly112,poly112part0] <;> ring
theorem denominator1 (v N Z : K) : poly111 v N 1 Z*poly73 v N 1 Z=poly113 v N 1 Z := by
  simp only [poly111,poly111part0,poly73,poly73part0,poly113,poly113part0] <;> ring
theorem numerator1 (v N Z : K) : poly112 v N 1 Z*poly73 v N 1 Z=poly110 v N 1 Z := by
  simp only [poly112,poly112part0,poly73,poly73part0,poly110,poly110part0] <;> ring
theorem target_denominator (v N Z : K) : poly52 v N 1 Z*poly113 v N 1 Z=poly113 v N 1 Z := by
  simp only [poly52,poly52part0,poly113,poly113part0,poly113,poly113part0] <;> ring
theorem target_numerator (v N Z : K) : poly106 v N 1 Z*poly113 v N 1 Z=poly106 v N 1 Z := by
  simp only [poly106,poly113,poly113part0,poly106] <;> ring
theorem cleared_sum (v N Z : K) : poly112 v N 1 Z + poly110 v N 1 Z=poly106 v N 1 Z := by
  simp only [poly112,poly112part0,poly110,poly110part0,poly106] <;> ring
theorem reduced_sum (v N Z : K) (h : Regular v N Z) : productValue11 v N Z + productValue12 v N Z=targetValue8 v N Z := by
  have hD := common_denominator_ne v N Z h
  have e0 := FirstFluxCommonDenominator.fraction (poly110 v N 1 Z) (poly111 v N 1 Z) (poly73 v N 1 Z) (poly113 v N 1 Z) (P11.product_denominator_ne v N Z h) hD (denominator0 v N Z)
  rw [numerator0] at e0
  have e1 := FirstFluxCommonDenominator.fraction (poly112 v N 1 Z) (poly111 v N 1 Z) (poly73 v N 1 Z) (poly113 v N 1 Z) (P12.product_denominator_ne v N Z h) hD (denominator1 v N Z)
  rw [numerator1] at e1
  have hT : poly52 v N 1 Z≠0 := by
    intro hz
    have he := target_denominator v N Z
    rw [hz,zero_mul] at he
    exact hD he.symm
  have et := FirstFluxCommonDenominator.fraction (poly106 v N 1 Z) (poly52 v N 1 Z) (poly113 v N 1 Z) (poly113 v N 1 Z) hT hD (target_denominator v N Z)
  rw [target_numerator] at et
  simp only [productValue11,productValue12,targetValue8]
  rw [e0,e1,et]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms reduced_sum
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.C8
