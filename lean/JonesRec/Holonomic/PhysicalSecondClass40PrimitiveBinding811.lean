import JonesRec.Skein.K811PhysicalSecondLocal40Assembly811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Data
namespace JonesRec.Holonomic.PhysicalSecondClass40PrimitiveBinding811
open JonesRec.Skein.K811PhysicalSecondLocal40Data811 PhysicalSecondPrimitiveData811
variable {K : Type*} [Field K]
theorem coefficient29_alias (v N Y W Z : K) :
    originalNode12 v N Y Z = originalCoefficient29 v N W Z := by
  unfold originalNode12 p35 p36 originalCoefficient29 coefficientNumerator29 coefficientDenominator29
  congr 1 <;> ring

theorem coefficient30_alias (v N Y W Z : K) :
    originalNode16 v N Y Z = originalCoefficient30 v N W Z := by
  unfold originalNode16 p38 p39 originalCoefficient30 coefficientNumerator30 coefficientDenominator30
  congr 1 <;> ring

theorem coefficient2_alias (v N Y W Z : K) :
    originalNode20 v N Y Z = originalCoefficient2 v N W Z := by
  unfold originalNode20 p1 originalCoefficient2 coefficientNumerator2 coefficientDenominator2
  congr 1 <;> ring

theorem primitive23_alias (v N Y Z : K) :
    originalNode23 v N Y Z = originalPrimitive12 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode13, originalNode14, originalNode15, originalNode17, originalNode18, originalNode19, originalNode21, originalNode22, originalNode23]
  simp only [coefficient29_alias v N Y (v^2*Y) Z, coefficient30_alias v N Y (v^2*Y) Z,
    coefficient2_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive12, primitiveNumerator12, primitiveDenominator12,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]

#print axioms primitive23_alias
theorem primitive34_alias (v N Y Z : K) :
    originalNode34 v N Y Z = originalPrimitive12 v N Y Z := by
  simp only [originalNode0, originalNode26, originalNode27, originalNode28, originalNode29, originalNode30, originalNode31, originalNode32, originalNode33, originalNode34]
  simp only [coefficient29_alias v N Y Y Z, coefficient30_alias v N Y Y Z,
    coefficient2_alias v N Y Y Z]
  simp [originalPrimitive12, primitiveNumerator12, primitiveDenominator12,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]

#print axioms primitive34_alias
open PhysicalSecondSelectedM811.Data
theorem matrix24_alias (v N Y Z : K) :
    originalNode24 v N Y Z = row40 v N Y Z 40 := by
  change p51 v N Y Z / p52 v N Y Z = value11 v N Y Z
  unfold p51 p52 value11 numerator11 denominator11
  congr 1 <;> ring
#print axioms matrix24_alias
end JonesRec.Holonomic.PhysicalSecondClass40PrimitiveBinding811
