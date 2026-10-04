import JonesRec.Skein.K811PhysicalSecondLocal38Assembly811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Holonomic.PhysicalSecondClass38PrimitiveBinding811
open JonesRec.Skein.K811PhysicalSecondLocal38Data811 PhysicalSecondPrimitiveData811
variable {K : Type*} [Field K]
theorem coefficient0_alias (v N Y W Z : K) :
    originalNode2 v N Y Z = originalCoefficient0 v N W Z := by
  unfold originalNode2 p2 p3 originalCoefficient0 coefficientNumerator0 coefficientDenominator0
  congr 1 <;> ring
theorem coefficient1_alias (v N Y W Z : K) :
    originalNode6 v N Y Z = originalCoefficient1 v N W Z := by
  unfold originalNode6 p5 p6 originalCoefficient1 coefficientNumerator1 coefficientDenominator1
  congr 1 <;> ring
theorem coefficient2_alias (v N Y W Z : K) :
    originalNode10 v N Y Z = originalCoefficient2 v N W Z := by
  unfold originalNode10 p1 originalCoefficient2 coefficientNumerator2 coefficientDenominator2
  congr 1 <;> ring
theorem coefficient15_alias (v N Y W Z : K) :
    originalNode16 v N Y Z = originalCoefficient15 v N W Z := by
  unfold originalNode16 p29 p30 originalCoefficient15 coefficientNumerator15 coefficientDenominator15
  congr 1 <;> ring
theorem coefficient16_alias (v N Y W Z : K) :
    originalNode19 v N Y Z = originalCoefficient16 v N W Z := by
  unfold originalNode19 p32 p33 originalCoefficient16 coefficientNumerator16 coefficientDenominator16
  congr 1 <;> ring
theorem coefficient19_alias (v N Y W Z : K) :
    originalNode28 v N Y Z = originalCoefficient19 v N W Z := by
  unfold originalNode28 p50 p51 originalCoefficient19 coefficientNumerator19 coefficientDenominator19
  congr 1 <;> ring
theorem coefficient20_alias (v N Y W Z : K) :
    originalNode31 v N Y Z = originalCoefficient20 v N W Z := by
  unfold originalNode31 p53 p54 originalCoefficient20 coefficientNumerator20 coefficientDenominator20
  congr 1 <;> ring
theorem coefficient26_alias (v N Y W Z : K) :
    originalNode40 v N Y Z = originalCoefficient26 v N W Z := by
  unfold originalNode40 p75 p76 originalCoefficient26 coefficientNumerator26 coefficientDenominator26
  congr 1 <;> ring
theorem coefficient27_alias (v N Y W Z : K) :
    originalNode43 v N Y Z = originalCoefficient27 v N W Z := by
  unfold originalNode43 p78 p79 originalCoefficient27 coefficientNumerator27 coefficientDenominator27
  congr 1 <;> ring
theorem coefficient28_alias (v N Y W Z : K) :
    originalNode46 v N Y Z = originalCoefficient28 v N W Z := by
  unfold originalNode46 p88 p89 originalCoefficient28 coefficientNumerator28 coefficientDenominator28
  congr 1 <;> ring
theorem unit22_alias (v N Y W Z : K) :
    originalNode22 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem unit34_alias (v N Y W Z : K) :
    originalNode34 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem unit50_alias (v N Y W Z : K) :
    originalNode50 v N Y Z = originalCoefficient2 v N W Z := by
  exact coefficient2_alias v N Y W Z
theorem primitive13_alias (v N Y Z : K) :
    originalNode13 v N Y Z = originalPrimitive0 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode3, originalNode4, originalNode5, originalNode7, originalNode8, originalNode9, originalNode11, originalNode12, originalNode13]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, coefficient26_alias v N Y (v^2*Y) Z, coefficient27_alias v N Y (v^2*Y) Z, coefficient28_alias v N Y (v^2*Y) Z, unit22_alias v N Y (v^2*Y) Z, unit34_alias v N Y (v^2*Y) Z, unit50_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive0, primitiveNumerator0, primitiveDenominator0,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive13_alias
theorem primitive25_alias (v N Y Z : K) :
    originalNode25 v N Y Z = originalPrimitive6 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode3, originalNode7, originalNode17, originalNode18, originalNode20, originalNode21, originalNode23, originalNode24, originalNode25]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, coefficient26_alias v N Y (v^2*Y) Z, coefficient27_alias v N Y (v^2*Y) Z, coefficient28_alias v N Y (v^2*Y) Z, unit22_alias v N Y (v^2*Y) Z, unit34_alias v N Y (v^2*Y) Z, unit50_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive6, primitiveNumerator6, primitiveDenominator6,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive25_alias
theorem primitive37_alias (v N Y Z : K) :
    originalNode37 v N Y Z = originalPrimitive8 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode3, originalNode7, originalNode29, originalNode30, originalNode32, originalNode33, originalNode35, originalNode36, originalNode37]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, coefficient26_alias v N Y (v^2*Y) Z, coefficient27_alias v N Y (v^2*Y) Z, coefficient28_alias v N Y (v^2*Y) Z, unit22_alias v N Y (v^2*Y) Z, unit34_alias v N Y (v^2*Y) Z, unit50_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive8, primitiveNumerator8, primitiveDenominator8,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive37_alias
theorem primitive53_alias (v N Y Z : K) :
    originalNode53 v N Y Z = originalPrimitive11 v N (v^2*Y) Z := by
  simp only [originalNode0, originalNode3, originalNode7, originalNode41, originalNode42, originalNode44, originalNode45, originalNode47, originalNode48, originalNode49, originalNode51, originalNode52, originalNode53]
  simp only [coefficient0_alias v N Y (v^2*Y) Z, coefficient1_alias v N Y (v^2*Y) Z, coefficient2_alias v N Y (v^2*Y) Z, coefficient15_alias v N Y (v^2*Y) Z, coefficient16_alias v N Y (v^2*Y) Z, coefficient19_alias v N Y (v^2*Y) Z, coefficient20_alias v N Y (v^2*Y) Z, coefficient26_alias v N Y (v^2*Y) Z, coefficient27_alias v N Y (v^2*Y) Z, coefficient28_alias v N Y (v^2*Y) Z, unit22_alias v N Y (v^2*Y) Z, unit34_alias v N Y (v^2*Y) Z, unit50_alias v N Y (v^2*Y) Z]
  simp [originalPrimitive11, primitiveNumerator11, primitiveDenominator11,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive53_alias
theorem primitive67_alias (v N Y Z : K) :
    originalNode67 v N Y Z = originalPrimitive11 v N Y Z := by
  simp only [originalNode0, originalNode56, originalNode57, originalNode58, originalNode59, originalNode60, originalNode61, originalNode62, originalNode63, originalNode64, originalNode65, originalNode66, originalNode67]
  simp only [coefficient0_alias v N Y Y Z, coefficient1_alias v N Y Y Z, coefficient2_alias v N Y Y Z, coefficient15_alias v N Y Y Z, coefficient16_alias v N Y Y Z, coefficient19_alias v N Y Y Z, coefficient20_alias v N Y Y Z, coefficient26_alias v N Y Y Z, coefficient27_alias v N Y Y Z, coefficient28_alias v N Y Y Z, unit22_alias v N Y Y Z, unit34_alias v N Y Y Z, unit50_alias v N Y Y Z]
  simp [originalPrimitive11, primitiveNumerator11, primitiveDenominator11,
    originalCoefficient2, coefficientNumerator2, coefficientDenominator2]
  <;> ring
#print axioms primitive67_alias
end JonesRec.Holonomic.PhysicalSecondClass38PrimitiveBinding811
