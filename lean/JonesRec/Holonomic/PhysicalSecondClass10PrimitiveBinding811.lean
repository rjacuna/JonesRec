import JonesRec.Skein.K811PhysicalSecondLocal10Assembly811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Holonomic.PhysicalSecondClass10PrimitiveBinding811
open JonesRec.Skein.K811PhysicalSecondLocal10Data811 PhysicalSecondPrimitiveData811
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

theorem coefficient3_alias (v N Y W Z : K) :
    originalNode23 v N Y Z = originalCoefficient3 v N W Z := by
  unfold originalNode23 p52 p53 originalCoefficient3 coefficientNumerator3 coefficientDenominator3
  congr 1 <;> ring

theorem coefficient4_alias (v N Y W Z : K) :
    originalNode26 v N Y Z = originalCoefficient4 v N W Z := by
  unfold originalNode26 p55 p6 originalCoefficient4 coefficientNumerator4 coefficientDenominator4
  congr 1 <;> ring

theorem coefficient5_alias (v N Y W Z : K) :
    originalNode35 v N Y Z = originalCoefficient5 v N W Z := by
  unfold originalNode35 p75 p76 originalCoefficient5 coefficientNumerator5 coefficientDenominator5
  congr 1 <;> ring

theorem coefficient6_alias (v N Y W Z : K) :
    originalNode38 v N Y Z = originalCoefficient6 v N W Z := by
  unfold originalNode38 p78 p79 originalCoefficient6 coefficientNumerator6 coefficientDenominator6
  congr 1 <;> ring

theorem coefficient7_alias (v N Y W Z : K) :
    originalNode47 v N Y Z = originalCoefficient7 v N W Z := by
  unfold originalNode47 p99 p100 originalCoefficient7 coefficientNumerator7 coefficientDenominator7
  congr 1 <;> ring

theorem coefficient8_alias (v N Y W Z : K) :
    originalNode50 v N Y Z = originalCoefficient8 v N W Z := by
  unfold originalNode50 p102 p103 originalCoefficient8 coefficientNumerator8 coefficientDenominator8
  congr 1 <;> ring

theorem coefficient9_alias (v N Y W Z : K) :
    originalNode53 v N Y Z = originalCoefficient9 v N W Z := by
  unfold originalNode53 p113 p114 originalCoefficient9 coefficientNumerator9 coefficientDenominator9
  congr 1 <;> ring

theorem unit29_alias (v N Y W Z : K) :
    originalNode29 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z

theorem unit41_alias (v N Y W Z : K) :
    originalNode41 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z

theorem unit57_alias (v N Y W Z : K) :
    originalNode57 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z

theorem primitive20_alias (v N Y Z : K) :
    originalNode20 v N Y Z = originalPrimitive0 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode10, originalNode11, originalNode12, originalNode14, originalNode15, originalNode16, originalNode18, originalNode19, originalNode20]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient3_alias v N Y (v^2*Y) Z, coefficient4_alias v N Y (v^2*Y) Z, coefficient5_alias v N Y (v^2*Y) Z, coefficient6_alias v N Y (v^2*Y) Z, coefficient7_alias v N Y (v^2*Y) Z, coefficient8_alias v N Y (v^2*Y) Z, coefficient9_alias v N Y (v^2*Y) Z, unit29_alias v N Y (v^2*Y) Z, unit41_alias v N Y (v^2*Y) Z, unit57_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive0, primitiveNumerator0, primitiveDenominator0,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive20_alias

theorem primitive32_alias (v N Y Z : K) :
    originalNode32 v N Y Z = originalPrimitive1 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode10, originalNode14, originalNode24, originalNode25, originalNode27, originalNode28, originalNode30, originalNode31, originalNode32]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient3_alias v N Y (v^2*Y) Z, coefficient4_alias v N Y (v^2*Y) Z, coefficient5_alias v N Y (v^2*Y) Z, coefficient6_alias v N Y (v^2*Y) Z, coefficient7_alias v N Y (v^2*Y) Z, coefficient8_alias v N Y (v^2*Y) Z, coefficient9_alias v N Y (v^2*Y) Z, unit29_alias v N Y (v^2*Y) Z, unit41_alias v N Y (v^2*Y) Z, unit57_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive1, primitiveNumerator1, primitiveDenominator1,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive32_alias

theorem primitive44_alias (v N Y Z : K) :
    originalNode44 v N Y Z = originalPrimitive2 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode10, originalNode14, originalNode36, originalNode37, originalNode39, originalNode40, originalNode42, originalNode43, originalNode44]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient3_alias v N Y (v^2*Y) Z, coefficient4_alias v N Y (v^2*Y) Z, coefficient5_alias v N Y (v^2*Y) Z, coefficient6_alias v N Y (v^2*Y) Z, coefficient7_alias v N Y (v^2*Y) Z, coefficient8_alias v N Y (v^2*Y) Z, coefficient9_alias v N Y (v^2*Y) Z, unit29_alias v N Y (v^2*Y) Z, unit41_alias v N Y (v^2*Y) Z, unit57_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive2, primitiveNumerator2, primitiveDenominator2,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive44_alias

theorem primitive60_alias (v N Y Z : K) :
    originalNode60 v N Y Z = originalPrimitive3 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode10, originalNode14, originalNode48, originalNode49, originalNode51, originalNode52, originalNode54, originalNode55, originalNode56, originalNode58, originalNode59, originalNode60]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient3_alias v N Y (v^2*Y) Z, coefficient4_alias v N Y (v^2*Y) Z, coefficient5_alias v N Y (v^2*Y) Z, coefficient6_alias v N Y (v^2*Y) Z, coefficient7_alias v N Y (v^2*Y) Z, coefficient8_alias v N Y (v^2*Y) Z, coefficient9_alias v N Y (v^2*Y) Z, unit29_alias v N Y (v^2*Y) Z, unit41_alias v N Y (v^2*Y) Z, unit57_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive3, primitiveNumerator3, primitiveDenominator3,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive60_alias

theorem primitive74_alias (v N Y Z : K) :
    originalNode74 v N Y Z = originalPrimitive3 v N Y Z := by
  simp only [originalNode0, originalNode63, originalNode64, originalNode65, originalNode66, originalNode67, originalNode68, originalNode69, originalNode70, originalNode71, originalNode72, originalNode73, originalNode74]
  simp only [coefficient0_alias v N Y Y Z, coefficient1_alias v N Y Y Z, coefficient2_alias v N Y Y Z, coefficient3_alias v N Y Y Z, coefficient4_alias v N Y Y Z, coefficient5_alias v N Y Y Z, coefficient6_alias v N Y Y Z, coefficient7_alias v N Y Y Z, coefficient8_alias v N Y Y Z, coefficient9_alias v N Y Y Z, unit29_alias v N Y Y Z, unit41_alias v N Y Y Z, unit57_alias v N Y Y Z]
  simp [originalPrimitive3, primitiveNumerator3, primitiveDenominator3,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive74_alias

end JonesRec.Holonomic.PhysicalSecondClass10PrimitiveBinding811
