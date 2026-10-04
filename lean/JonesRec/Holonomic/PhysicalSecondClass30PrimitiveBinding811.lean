import JonesRec.Skein.K811PhysicalSecondLocal30Assembly811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Holonomic.PhysicalSecondClass30PrimitiveBinding811
open JonesRec.Skein.K811PhysicalSecondLocal30Data811 PhysicalSecondPrimitiveData811
variable {K : Type*} [Field K]
theorem coefficient0_alias (v N Y W Z : K) :
    originalNode9 v N Y Z = originalCoefficient0 v N W Z := by
  unfold originalNode9 p25 p26 originalCoefficient0 coefficientNumerator0 coefficientDenominator0
  congr 1 <;> ring
theorem coefficient1_alias (v N Y W Z : K) :
    originalNode13 v N Y Z = originalCoefficient1 v N W Z := by
  unfold originalNode13 p28 p29 originalCoefficient1 coefficientNumerator1 coefficientDenominator1
  congr 1 <;> ring
theorem coefficient2_alias (v N Y W Z : K) :
    originalNode17 v N Y Z = originalCoefficient2 v N W Z := by
  unfold originalNode17 p1 originalCoefficient2 coefficientNumerator2 coefficientDenominator2
  congr 1 <;> ring
theorem coefficient15_alias (v N Y W Z : K) :
    originalNode23 v N Y Z = originalCoefficient15 v N W Z := by
  unfold originalNode23 p52 p53 originalCoefficient15 coefficientNumerator15 coefficientDenominator15
  congr 1 <;> ring
theorem coefficient16_alias (v N Y W Z : K) :
    originalNode26 v N Y Z = originalCoefficient16 v N W Z := by
  unfold originalNode26 p55 p56 originalCoefficient16 coefficientNumerator16 coefficientDenominator16
  congr 1 <;> ring
theorem coefficient17_alias (v N Y W Z : K) :
    originalNode35 v N Y Z = originalCoefficient17 v N W Z := by
  unfold originalNode35 p77 p78 originalCoefficient17 coefficientNumerator17 coefficientDenominator17
  congr 1 <;> ring
theorem coefficient18_alias (v N Y W Z : K) :
    originalNode38 v N Y Z = originalCoefficient18 v N W Z := by
  unfold originalNode38 p80 p81 originalCoefficient18 coefficientNumerator18 coefficientDenominator18
  congr 1 <;> ring
theorem coefficient19_alias (v N Y W Z : K) :
    originalNode47 v N Y Z = originalCoefficient19 v N W Z := by
  unfold originalNode47 p103 p104 originalCoefficient19 coefficientNumerator19 coefficientDenominator19
  congr 1 <;> ring
theorem coefficient20_alias (v N Y W Z : K) :
    originalNode50 v N Y Z = originalCoefficient20 v N W Z := by
  unfold originalNode50 p106 p107 originalCoefficient20 coefficientNumerator20 coefficientDenominator20
  congr 1 <;> ring
theorem coefficient5_alias (v N Y W Z : K) :
    originalNode58 v N Y Z = originalCoefficient5 v N W Z := by
  unfold originalNode58 p126 p127 originalCoefficient5 coefficientNumerator5 coefficientDenominator5
  congr 1 <;> ring
theorem coefficient6_alias (v N Y W Z : K) :
    originalNode61 v N Y Z = originalCoefficient6 v N W Z := by
  unfold originalNode61 p129 p130 originalCoefficient6 coefficientNumerator6 coefficientDenominator6
  congr 1 <;> ring
theorem coefficient21_alias (v N Y W Z : K) :
    originalNode70 v N Y Z = originalCoefficient21 v N W Z := by
  unfold originalNode70 p150 p151 originalCoefficient21 coefficientNumerator21 coefficientDenominator21
  congr 1 <;> ring
theorem coefficient22_alias (v N Y W Z : K) :
    originalNode73 v N Y Z = originalCoefficient22 v N W Z := by
  unfold originalNode73 p153 p154 originalCoefficient22 coefficientNumerator22 coefficientDenominator22
  congr 1 <;> ring
theorem coefficient23_alias (v N Y W Z : K) :
    originalNode76 v N Y Z = originalCoefficient23 v N W Z := by
  unfold originalNode76 p166 p167 originalCoefficient23 coefficientNumerator23 coefficientDenominator23
  congr 1 <;> ring
theorem unit29_alias (v N Y W Z : K) :
    originalNode29 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem unit41_alias (v N Y W Z : K) :
    originalNode41 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem unit53_alias (v N Y W Z : K) :
    originalNode53 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem unit64_alias (v N Y W Z : K) :
    originalNode64 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem unit80_alias (v N Y W Z : K) :
    originalNode80 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem primitive20_alias (v N Y Z : K) :
    originalNode20 v N Y Z = originalPrimitive0 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode10, originalNode11, originalNode12, originalNode14, originalNode15, originalNode16, originalNode18, originalNode19, originalNode20]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient17_alias v N Y (v^2*Y) Z, coefficient18_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, coefficient5_alias v N Y (v^2*Y) Z, coefficient6_alias v N Y (v^2*Y) Z, coefficient21_alias v N Y (v^2*Y) Z, coefficient22_alias v N Y (v^2*Y) Z, coefficient23_alias v N Y (v^2*Y) Z, unit29_alias v N Y (v^2*Y) Z, unit41_alias v N Y (v^2*Y) Z, unit53_alias v N Y (v^2*Y) Z, unit64_alias v N Y (v^2*Y) Z, unit80_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive0, primitiveNumerator0, primitiveDenominator0,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive20_alias
theorem primitive32_alias (v N Y Z : K) :
    originalNode32 v N Y Z = originalPrimitive6 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode10, originalNode14, originalNode24, originalNode25, originalNode27, originalNode28, originalNode30, originalNode31, originalNode32]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient17_alias v N Y (v^2*Y) Z, coefficient18_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, coefficient5_alias v N Y (v^2*Y) Z, coefficient6_alias v N Y (v^2*Y) Z, coefficient21_alias v N Y (v^2*Y) Z, coefficient22_alias v N Y (v^2*Y) Z, coefficient23_alias v N Y (v^2*Y) Z, unit29_alias v N Y (v^2*Y) Z, unit41_alias v N Y (v^2*Y) Z, unit53_alias v N Y (v^2*Y) Z, unit64_alias v N Y (v^2*Y) Z, unit80_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive6, primitiveNumerator6, primitiveDenominator6,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive32_alias
theorem primitive44_alias (v N Y Z : K) :
    originalNode44 v N Y Z = originalPrimitive7 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode10, originalNode14, originalNode36, originalNode37, originalNode39, originalNode40, originalNode42, originalNode43, originalNode44]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient17_alias v N Y (v^2*Y) Z, coefficient18_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, coefficient5_alias v N Y (v^2*Y) Z, coefficient6_alias v N Y (v^2*Y) Z, coefficient21_alias v N Y (v^2*Y) Z, coefficient22_alias v N Y (v^2*Y) Z, coefficient23_alias v N Y (v^2*Y) Z, unit29_alias v N Y (v^2*Y) Z, unit41_alias v N Y (v^2*Y) Z, unit53_alias v N Y (v^2*Y) Z, unit64_alias v N Y (v^2*Y) Z, unit80_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive7, primitiveNumerator7, primitiveDenominator7,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive44_alias
theorem primitive56_alias (v N Y Z : K) :
    originalNode56 v N Y Z = originalPrimitive8 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode10, originalNode14, originalNode48, originalNode49, originalNode51, originalNode52, originalNode54, originalNode55, originalNode56]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient17_alias v N Y (v^2*Y) Z, coefficient18_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, coefficient5_alias v N Y (v^2*Y) Z, coefficient6_alias v N Y (v^2*Y) Z, coefficient21_alias v N Y (v^2*Y) Z, coefficient22_alias v N Y (v^2*Y) Z, coefficient23_alias v N Y (v^2*Y) Z, unit29_alias v N Y (v^2*Y) Z, unit41_alias v N Y (v^2*Y) Z, unit53_alias v N Y (v^2*Y) Z, unit64_alias v N Y (v^2*Y) Z, unit80_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive8, primitiveNumerator8, primitiveDenominator8,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive56_alias
theorem primitive67_alias (v N Y Z : K) :
    originalNode67 v N Y Z = originalPrimitive2 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode10, originalNode14, originalNode59, originalNode60, originalNode62, originalNode63, originalNode65, originalNode66, originalNode67]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient17_alias v N Y (v^2*Y) Z, coefficient18_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, coefficient5_alias v N Y (v^2*Y) Z, coefficient6_alias v N Y (v^2*Y) Z, coefficient21_alias v N Y (v^2*Y) Z, coefficient22_alias v N Y (v^2*Y) Z, coefficient23_alias v N Y (v^2*Y) Z, unit29_alias v N Y (v^2*Y) Z, unit41_alias v N Y (v^2*Y) Z, unit53_alias v N Y (v^2*Y) Z, unit64_alias v N Y (v^2*Y) Z, unit80_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive2, primitiveNumerator2, primitiveDenominator2,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive67_alias
theorem primitive83_alias (v N Y Z : K) :
    originalNode83 v N Y Z = originalPrimitive9 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode10, originalNode14, originalNode71, originalNode72, originalNode74, originalNode75, originalNode77, originalNode78, originalNode79, originalNode81, originalNode82, originalNode83]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient17_alias v N Y (v^2*Y) Z, coefficient18_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, coefficient5_alias v N Y (v^2*Y) Z, coefficient6_alias v N Y (v^2*Y) Z, coefficient21_alias v N Y (v^2*Y) Z, coefficient22_alias v N Y (v^2*Y) Z, coefficient23_alias v N Y (v^2*Y) Z, unit29_alias v N Y (v^2*Y) Z, unit41_alias v N Y (v^2*Y) Z, unit53_alias v N Y (v^2*Y) Z, unit64_alias v N Y (v^2*Y) Z, unit80_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive9, primitiveNumerator9, primitiveDenominator9,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive83_alias
theorem primitive97_alias (v N Y Z : K) :
    originalNode97 v N Y Z = originalPrimitive9 v N Y Z := by
  simp only [originalNode0, originalNode86, originalNode87, originalNode88, originalNode89, originalNode90, originalNode91, originalNode92, originalNode93, originalNode94, originalNode95, originalNode96, originalNode97]
  simp only [coefficient0_alias v N Y Y Z, coefficient1_alias v N Y Y Z, coefficient2_alias v N Y Y Z, coefficient15_alias v N Y Y Z, coefficient16_alias v N Y Y Z, coefficient17_alias v N Y Y Z, coefficient18_alias v N Y Y Z, coefficient19_alias v N Y Y Z, coefficient20_alias v N Y Y Z, coefficient5_alias v N Y Y Z, coefficient6_alias v N Y Y Z, coefficient21_alias v N Y Y Z, coefficient22_alias v N Y Y Z, coefficient23_alias v N Y Y Z, unit29_alias v N Y Y Z, unit41_alias v N Y Y Z, unit53_alias v N Y Y Z, unit64_alias v N Y Y Z, unit80_alias v N Y Y Z]
  simp [originalPrimitive9, primitiveNumerator9, primitiveDenominator9,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive97_alias
end JonesRec.Holonomic.PhysicalSecondClass30PrimitiveBinding811
