import JonesRec.Skein.K811PhysicalSecondLocal26Assembly811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Holonomic.PhysicalSecondClass26PrimitiveBinding811
open JonesRec.Skein.K811PhysicalSecondLocal26Data811 PhysicalSecondPrimitiveData811
variable {K : Type*} [Field K]
theorem coefficient0_alias (v N Y W Z : K) :
    originalNode8 v N Y Z = originalCoefficient0 v N W Z := by
  unfold originalNode8 p22 p23 originalCoefficient0 coefficientNumerator0 coefficientDenominator0
  congr 1 <;> ring
theorem coefficient1_alias (v N Y W Z : K) :
    originalNode12 v N Y Z = originalCoefficient1 v N W Z := by
  unfold originalNode12 p25 p26 originalCoefficient1 coefficientNumerator1 coefficientDenominator1
  congr 1 <;> ring
theorem coefficient2_alias (v N Y W Z : K) :
    originalNode16 v N Y Z = originalCoefficient2 v N W Z := by
  unfold originalNode16 p1 originalCoefficient2 coefficientNumerator2 coefficientDenominator2
  congr 1 <;> ring
theorem coefficient15_alias (v N Y W Z : K) :
    originalNode22 v N Y Z = originalCoefficient15 v N W Z := by
  unfold originalNode22 p48 p49 originalCoefficient15 coefficientNumerator15 coefficientDenominator15
  congr 1 <;> ring
theorem coefficient16_alias (v N Y W Z : K) :
    originalNode25 v N Y Z = originalCoefficient16 v N W Z := by
  unfold originalNode25 p51 p52 originalCoefficient16 coefficientNumerator16 coefficientDenominator16
  congr 1 <;> ring
theorem coefficient19_alias (v N Y W Z : K) :
    originalNode34 v N Y Z = originalCoefficient19 v N W Z := by
  unfold originalNode34 p69 p70 originalCoefficient19 coefficientNumerator19 coefficientDenominator19
  congr 1 <;> ring
theorem coefficient20_alias (v N Y W Z : K) :
    originalNode37 v N Y Z = originalCoefficient20 v N W Z := by
  unfold originalNode37 p72 p73 originalCoefficient20 coefficientNumerator20 coefficientDenominator20
  congr 1 <;> ring
theorem unit28_alias (v N Y W Z : K) :
    originalNode28 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem unit40_alias (v N Y W Z : K) :
    originalNode40 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem primitive19_alias (v N Y Z : K) :
    originalNode19 v N Y Z = originalPrimitive0 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode9, originalNode10, originalNode11, originalNode13, originalNode14, originalNode15, originalNode17, originalNode18, originalNode19]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, unit28_alias v N Y (v^2*Y) Z, unit40_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive0, primitiveNumerator0, primitiveDenominator0,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
#print axioms primitive19_alias
theorem primitive31_alias (v N Y Z : K) :
    originalNode31 v N Y Z = originalPrimitive6 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode9, originalNode13, originalNode23, originalNode24, originalNode26, originalNode27, originalNode29, originalNode30, originalNode31]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, unit28_alias v N Y (v^2*Y) Z, unit40_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive6, primitiveNumerator6, primitiveDenominator6,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
#print axioms primitive31_alias
theorem primitive43_alias (v N Y Z : K) :
    originalNode43 v N Y Z = originalPrimitive8 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode9, originalNode13, originalNode35, originalNode36, originalNode38, originalNode39, originalNode41, originalNode42, originalNode43]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, unit28_alias v N Y (v^2*Y) Z, unit40_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive8, primitiveNumerator8, primitiveDenominator8,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
#print axioms primitive43_alias
theorem primitive54_alias (v N Y Z : K) :
    originalNode54 v N Y Z = originalPrimitive8 v N Y Z := by
  simp only [originalNode0, originalNode46, originalNode47, originalNode48, originalNode49, originalNode50, originalNode51, originalNode52, originalNode53, originalNode54]
  simp only [coefficient0_alias v N Y Y Z, coefficient1_alias v N Y Y Z, coefficient2_alias v N Y Y Z, coefficient15_alias v N Y Y Z, coefficient16_alias v N Y Y Z, coefficient19_alias v N Y Y Z, coefficient20_alias v N Y Y Z, unit28_alias v N Y Y Z, unit40_alias v N Y Y Z]
  simp [originalPrimitive8, primitiveNumerator8, primitiveDenominator8,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
#print axioms primitive54_alias
end JonesRec.Holonomic.PhysicalSecondClass26PrimitiveBinding811
