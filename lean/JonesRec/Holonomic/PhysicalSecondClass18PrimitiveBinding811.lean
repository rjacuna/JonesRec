import JonesRec.Skein.K811PhysicalSecondLocal18Assembly811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Holonomic.PhysicalSecondClass18PrimitiveBinding811
open JonesRec.Skein.K811PhysicalSecondLocal18Data811 PhysicalSecondPrimitiveData811
variable {K : Type*} [Field K]
theorem coefficient0_alias (v N Y W Z : K) :
    originalNode12 v N Y Z = originalCoefficient0 v N W Z := by
  unfold originalNode12 p35 p36 originalCoefficient0 coefficientNumerator0 coefficientDenominator0
  congr 1 <;> ring
theorem coefficient1_alias (v N Y W Z : K) :
    originalNode16 v N Y Z = originalCoefficient1 v N W Z := by
  unfold originalNode16 p38 p39 originalCoefficient1 coefficientNumerator1 coefficientDenominator1
  congr 1 <;> ring
theorem coefficient2_alias (v N Y W Z : K) :
    originalNode20 v N Y Z = originalCoefficient2 v N W Z := by
  unfold originalNode20 p1 originalCoefficient2 coefficientNumerator2 coefficientDenominator2
  congr 1 <;> ring
theorem coefficient15_alias (v N Y W Z : K) :
    originalNode26 v N Y Z = originalCoefficient15 v N W Z := by
  unfold originalNode26 p61 p62 originalCoefficient15 coefficientNumerator15 coefficientDenominator15
  congr 1 <;> ring
theorem coefficient16_alias (v N Y W Z : K) :
    originalNode29 v N Y Z = originalCoefficient16 v N W Z := by
  unfold originalNode29 p64 p65 originalCoefficient16 coefficientNumerator16 coefficientDenominator16
  congr 1 <;> ring
theorem coefficient17_alias (v N Y W Z : K) :
    originalNode38 v N Y Z = originalCoefficient17 v N W Z := by
  unfold originalNode38 p86 p87 originalCoefficient17 coefficientNumerator17 coefficientDenominator17
  congr 1 <;> ring
theorem coefficient18_alias (v N Y W Z : K) :
    originalNode41 v N Y Z = originalCoefficient18 v N W Z := by
  unfold originalNode41 p89 p90 originalCoefficient18 coefficientNumerator18 coefficientDenominator18
  congr 1 <;> ring
theorem coefficient19_alias (v N Y W Z : K) :
    originalNode50 v N Y Z = originalCoefficient19 v N W Z := by
  unfold originalNode50 p113 p114 originalCoefficient19 coefficientNumerator19 coefficientDenominator19
  congr 1 <;> ring
theorem coefficient20_alias (v N Y W Z : K) :
    originalNode53 v N Y Z = originalCoefficient20 v N W Z := by
  unfold originalNode53 p116 p117 originalCoefficient20 coefficientNumerator20 coefficientDenominator20
  congr 1 <;> ring
theorem unit32_alias (v N Y W Z : K) :
    originalNode32 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem unit44_alias (v N Y W Z : K) :
    originalNode44 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem unit56_alias (v N Y W Z : K) :
    originalNode56 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem primitive23_alias (v N Y Z : K) :
    originalNode23 v N Y Z = originalPrimitive0 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode13, originalNode14, originalNode15, originalNode17, originalNode18, originalNode19, originalNode21, originalNode22, originalNode23]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient17_alias v N Y (v^2*Y) Z, coefficient18_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, unit32_alias v N Y (v^2*Y) Z, unit44_alias v N Y (v^2*Y) Z, unit56_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive0, primitiveNumerator0, primitiveDenominator0,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
#print axioms primitive23_alias
theorem primitive35_alias (v N Y Z : K) :
    originalNode35 v N Y Z = originalPrimitive6 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode13, originalNode17, originalNode27, originalNode28, originalNode30, originalNode31, originalNode33, originalNode34, originalNode35]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient17_alias v N Y (v^2*Y) Z, coefficient18_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, unit32_alias v N Y (v^2*Y) Z, unit44_alias v N Y (v^2*Y) Z, unit56_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive6, primitiveNumerator6, primitiveDenominator6,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
#print axioms primitive35_alias
theorem primitive47_alias (v N Y Z : K) :
    originalNode47 v N Y Z = originalPrimitive7 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode13, originalNode17, originalNode39, originalNode40, originalNode42, originalNode43, originalNode45, originalNode46, originalNode47]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient17_alias v N Y (v^2*Y) Z, coefficient18_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, unit32_alias v N Y (v^2*Y) Z, unit44_alias v N Y (v^2*Y) Z, unit56_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive7, primitiveNumerator7, primitiveDenominator7,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
#print axioms primitive47_alias
theorem primitive59_alias (v N Y Z : K) :
    originalNode59 v N Y Z = originalPrimitive8 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode13, originalNode17, originalNode51, originalNode52, originalNode54, originalNode55, originalNode57, originalNode58, originalNode59]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient17_alias v N Y (v^2*Y) Z, coefficient18_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, unit32_alias v N Y (v^2*Y) Z, unit44_alias v N Y (v^2*Y) Z, unit56_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive8, primitiveNumerator8, primitiveDenominator8,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
#print axioms primitive59_alias
theorem primitive69_alias (v N Y Z : K) :
    originalNode69 v N Y Z = originalPrimitive6 v N Y Z := by
  simp only [originalNode0, originalNode61, originalNode62, originalNode63, originalNode64, originalNode65, originalNode66, originalNode67, originalNode68, originalNode69]
  simp only [coefficient0_alias v N Y Y Z, coefficient1_alias v N Y Y Z, coefficient2_alias v N Y Y Z, coefficient15_alias v N Y Y Z, coefficient16_alias v N Y Y Z, coefficient17_alias v N Y Y Z, coefficient18_alias v N Y Y Z, coefficient19_alias v N Y Y Z, coefficient20_alias v N Y Y Z, unit32_alias v N Y Y Z, unit44_alias v N Y Y Z, unit56_alias v N Y Y Z]
  simp [originalPrimitive6, primitiveNumerator6, primitiveDenominator6,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
#print axioms primitive69_alias
end JonesRec.Holonomic.PhysicalSecondClass18PrimitiveBinding811
