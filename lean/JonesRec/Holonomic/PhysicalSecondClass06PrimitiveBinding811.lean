import JonesRec.Holonomic.PhysicalSecondLocal06Assembly811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Holonomic.PhysicalSecondClass06PrimitiveBinding811
open PhysicalSecondLocal06Data811 PhysicalSecondPrimitiveData811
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

theorem coefficient3_alias (v N Y W Z : K) :
    originalNode26 v N Y Z = originalCoefficient3 v N W Z := by
  unfold originalNode26 p61 p62 originalCoefficient3 coefficientNumerator3 coefficientDenominator3
  congr 1 <;> ring

theorem coefficient4_alias (v N Y W Z : K) :
    originalNode29 v N Y Z = originalCoefficient4 v N W Z := by
  unfold originalNode29 p64 p65 originalCoefficient4 coefficientNumerator4 coefficientDenominator4
  congr 1 <;> ring

theorem primitive23_alias (v N Y Z : K) :
    originalNode23 v N Y Z = originalPrimitive0 v N (v^2*Y) Z := by
  simp only [originalNode13, originalNode14, originalNode15, originalNode17, originalNode18, originalNode19, originalNode21, originalNode22, originalNode23, originalNode0]
  simp only [coefficient0_alias v N Y (v^2*Y) Z,
    coefficient1_alias v N Y (v^2*Y) Z,
    coefficient2_alias v N Y (v^2*Y) Z,
    coefficient3_alias v N Y (v^2*Y) Z,
    coefficient4_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive0, primitiveNumerator0, primitiveDenominator0,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2, p1]

#print axioms primitive23_alias
theorem primitive35_alias (v N Y Z : K) :
    originalNode35 v N Y Z = originalPrimitive1 v N (v^2*Y) Z := by
  simp only [originalNode27, originalNode28, originalNode30, originalNode31, originalNode33, originalNode34, originalNode35, originalNode17, originalNode32, originalNode13, originalNode0]
  simp only [coefficient0_alias v N Y (v^2*Y) Z,
    coefficient1_alias v N Y (v^2*Y) Z,
    coefficient2_alias v N Y (v^2*Y) Z,
    coefficient3_alias v N Y (v^2*Y) Z,
    coefficient4_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive1, primitiveNumerator1, primitiveDenominator1,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2, p1]

#print axioms primitive35_alias
theorem primitive46_alias (v N Y Z : K) :
    originalNode46 v N Y Z = originalPrimitive1 v N Y Z := by
  simp only [originalNode38, originalNode39, originalNode40, originalNode41, originalNode42, originalNode43, originalNode44, originalNode45, originalNode46, originalNode0, originalNode32]
  simp only [coefficient0_alias v N Y Y Z,
    coefficient1_alias v N Y Y Z,
    coefficient2_alias v N Y Y Z,
    coefficient3_alias v N Y Y Z,
    coefficient4_alias v N Y Y Z]
  simp [originalPrimitive1, primitiveNumerator1, primitiveDenominator1,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2, p1]

#print axioms primitive46_alias
end JonesRec.Holonomic.PhysicalSecondClass06PrimitiveBinding811
