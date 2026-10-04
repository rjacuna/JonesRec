import JonesRec.Skein.K811PhysicalSecondLocal42Assembly811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Holonomic.PhysicalSecondClass42PrimitiveBinding811
open JonesRec.Skein.K811PhysicalSecondLocal42Data811 PhysicalSecondPrimitiveData811
variable {K : Type*} [Field K]
theorem coefficient15_alias (v N Y W Z : K) :
    originalNode9 v N Y Z = originalCoefficient15 v N W Z := by
  unfold originalNode9 p25 p26 originalCoefficient15 coefficientNumerator15 coefficientDenominator15
  congr 1 <;> ring
theorem coefficient16_alias (v N Y W Z : K) :
    originalNode13 v N Y Z = originalCoefficient16 v N W Z := by
  unfold originalNode13 p28 p29 originalCoefficient16 coefficientNumerator16 coefficientDenominator16
  congr 1 <;> ring
theorem coefficient2_alias (v N Y W Z : K) :
    originalNode17 v N Y Z = originalCoefficient2 v N W Z := by
  unfold originalNode17 p1 originalCoefficient2 coefficientNumerator2 coefficientDenominator2
  congr 1 <;> ring
theorem coefficient29_alias (v N Y W Z : K) :
    originalNode23 v N Y Z = originalCoefficient29 v N W Z := by
  unfold originalNode23 p52 p53 originalCoefficient29 coefficientNumerator29 coefficientDenominator29
  congr 1 <;> ring
theorem coefficient30_alias (v N Y W Z : K) :
    originalNode26 v N Y Z = originalCoefficient30 v N W Z := by
  unfold originalNode26 p55 p56 originalCoefficient30 coefficientNumerator30 coefficientDenominator30
  congr 1 <;> ring
theorem coefficient31_alias (v N Y W Z : K) :
    originalNode35 v N Y Z = originalCoefficient31 v N W Z := by
  unfold originalNode35 p76 p77 originalCoefficient31 coefficientNumerator31 coefficientDenominator31
  congr 1 <;> ring
theorem coefficient32_alias (v N Y W Z : K) :
    originalNode38 v N Y Z = originalCoefficient32 v N W Z := by
  unfold originalNode38 p79 p80 originalCoefficient32 coefficientNumerator32 coefficientDenominator32
  congr 1 <;> ring
theorem coefficient33_alias (v N Y W Z : K) :
    originalNode41 v N Y Z = originalCoefficient33 v N W Z := by
  unfold originalNode41 p93 p94 originalCoefficient33 coefficientNumerator33 coefficientDenominator33
  congr 1 <;> ring
theorem unit29_alias (v N Y W Z : K) :
    originalNode29 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem unit45_alias (v N Y W Z : K) :
    originalNode45 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem primitive20_alias (v N Y Z : K) :
    originalNode20 v N Y Z = originalPrimitive6 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode10, originalNode11, originalNode12, originalNode14, originalNode15, originalNode16, originalNode18, originalNode19, originalNode20]
  simp only [coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient29_alias v N Y (v^2*Y) Z, coefficient30_alias v N Y (v^2*Y) Z, coefficient31_alias v N Y (v^2*Y) Z, coefficient32_alias v N Y (v^2*Y) Z, coefficient33_alias v N Y (v^2*Y) Z, unit29_alias v N Y (v^2*Y) Z, unit45_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive6, primitiveNumerator6, primitiveDenominator6,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive20_alias
theorem primitive32_alias (v N Y Z : K) :
    originalNode32 v N Y Z = originalPrimitive12 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode10, originalNode14, originalNode24, originalNode25, originalNode27, originalNode28, originalNode30, originalNode31, originalNode32]
  simp only [coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient29_alias v N Y (v^2*Y) Z, coefficient30_alias v N Y (v^2*Y) Z, coefficient31_alias v N Y (v^2*Y) Z, coefficient32_alias v N Y (v^2*Y) Z, coefficient33_alias v N Y (v^2*Y) Z, unit29_alias v N Y (v^2*Y) Z, unit45_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive12, primitiveNumerator12, primitiveDenominator12,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive32_alias
theorem primitive48_alias (v N Y Z : K) :
    originalNode48 v N Y Z = originalPrimitive13 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode10, originalNode14, originalNode36, originalNode37, originalNode39, originalNode40, originalNode42, originalNode43, originalNode44, originalNode46, originalNode47, originalNode48]
  simp only [coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient29_alias v N Y (v^2*Y) Z, coefficient30_alias v N Y (v^2*Y) Z, coefficient31_alias v N Y (v^2*Y) Z, coefficient32_alias v N Y (v^2*Y) Z, coefficient33_alias v N Y (v^2*Y) Z, unit29_alias v N Y (v^2*Y) Z, unit45_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive13, primitiveNumerator13, primitiveDenominator13,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive48_alias
theorem primitive62_alias (v N Y Z : K) :
    originalNode62 v N Y Z = originalPrimitive13 v N Y Z := by
  simp only [originalNode0, originalNode51, originalNode52, originalNode53, originalNode54, originalNode55, originalNode56, originalNode57, originalNode58, originalNode59, originalNode60, originalNode61, originalNode62]
  simp only [coefficient15_alias v N Y Y Z, coefficient16_alias v N Y Y Z, coefficient2_alias v N Y Y Z, coefficient29_alias v N Y Y Z, coefficient30_alias v N Y Y Z, coefficient31_alias v N Y Y Z, coefficient32_alias v N Y Y Z, coefficient33_alias v N Y Y Z, unit29_alias v N Y Y Z, unit45_alias v N Y Y Z]
  simp [originalPrimitive13, primitiveNumerator13, primitiveDenominator13,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive62_alias
end JonesRec.Holonomic.PhysicalSecondClass42PrimitiveBinding811
