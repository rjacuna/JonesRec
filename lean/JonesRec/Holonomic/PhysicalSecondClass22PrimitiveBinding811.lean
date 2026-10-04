import JonesRec.Skein.K811PhysicalSecondLocal22Assembly811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Holonomic.PhysicalSecondClass22PrimitiveBinding811
open JonesRec.Skein.K811PhysicalSecondLocal22Data811 PhysicalSecondPrimitiveData811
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

theorem coefficient17_alias (v N Y W Z : K) :
    originalNode26 v N Y Z = originalCoefficient17 v N W Z := by
  unfold originalNode26 p61 p62 originalCoefficient17 coefficientNumerator17 coefficientDenominator17
  congr 1 <;> ring

theorem coefficient18_alias (v N Y W Z : K) :
    originalNode29 v N Y Z = originalCoefficient18 v N W Z := by
  unfold originalNode29 p64 p65 originalCoefficient18 coefficientNumerator18 coefficientDenominator18
  congr 1 <;> ring

theorem primitive23_alias (v N Y Z : K) :
    originalNode23 v N Y Z = originalPrimitive0 v N (v^2*Y) Z := by
  simp only [originalNode13, originalNode14, originalNode15, originalNode17, originalNode18, originalNode19, originalNode21, originalNode22, originalNode23, originalNode0]
  simp only [coefficient0_alias v N Y (v^2*Y) Z,
    coefficient1_alias v N Y (v^2*Y) Z,
    coefficient2_alias v N Y (v^2*Y) Z,
    coefficient17_alias v N Y (v^2*Y) Z,
    coefficient18_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive0, primitiveNumerator0, primitiveDenominator0,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2, p1]

#print axioms primitive23_alias
theorem primitive35_alias (v N Y Z : K) :
    originalNode35 v N Y Z = originalPrimitive7 v N (v^2*Y) Z := by
  simp only [originalNode27, originalNode28, originalNode30, originalNode31, originalNode33, originalNode34, originalNode35, originalNode17, originalNode32, originalNode13, originalNode0]
  simp only [coefficient0_alias v N Y (v^2*Y) Z,
    coefficient1_alias v N Y (v^2*Y) Z,
    coefficient2_alias v N Y (v^2*Y) Z,
    coefficient17_alias v N Y (v^2*Y) Z,
    coefficient18_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive7, primitiveNumerator7, primitiveDenominator7,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2, p1]

#print axioms primitive35_alias
theorem primitive46_alias (v N Y Z : K) :
    originalNode46 v N Y Z = originalPrimitive7 v N Y Z := by
  simp only [originalNode38, originalNode39, originalNode40, originalNode41, originalNode42, originalNode43, originalNode44, originalNode45, originalNode46, originalNode0, originalNode32]
  simp only [coefficient0_alias v N Y Y Z,
    coefficient1_alias v N Y Y Z,
    coefficient2_alias v N Y Y Z,
    coefficient17_alias v N Y Y Z,
    coefficient18_alias v N Y Y Z]
  simp [originalPrimitive7, primitiveNumerator7, primitiveDenominator7,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2, p1]

#print axioms primitive46_alias
end JonesRec.Holonomic.PhysicalSecondClass22PrimitiveBinding811
