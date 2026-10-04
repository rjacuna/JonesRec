import JonesRec.Skein.K811PhysicalSecondLocal08Assembly811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Bindings
import JonesRec.Holonomic.ThirdSourceMoments811
namespace JonesRec.Skein.K811PhysicalLocal08SourceAliases
open K811PhysicalSecondLocal08Data811 Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.ThirdSourceMoments811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem coefficient5_alias (v N Y Z : K) : originalNode12 v N Y Z = originalCoefficient5 v N Y Z := by
  simp only [originalNode12,originalCoefficient5,coefficientNumerator5,coefficientDenominator5,K811PhysicalSecondLocal08Data811.p35,K811PhysicalSecondLocal08Data811.p36]
  all_goals (congr 1 <;> ring)
#print axioms coefficient5_alias
theorem coefficient6_alias (v N Y Z : K) : originalNode16 v N Y Z = originalCoefficient6 v N Y Z := by
  simp only [originalNode16,originalCoefficient6,coefficientNumerator6,coefficientDenominator6,K811PhysicalSecondLocal08Data811.p38,K811PhysicalSecondLocal08Data811.p39]
  all_goals (congr 1 <;> ring)
#print axioms coefficient6_alias
theorem coefficient2_alias (v N Y Z : K) : originalNode20 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode20,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,K811PhysicalSecondLocal08Data811.p1]
  all_goals (congr 1 <;> ring)
#print axioms coefficient2_alias
theorem primitive_old_alias (v N Y Z : K) : originalNode34 v N Y Z = originalPrimitive2 v N Y Z := by
  simp only [originalNode0,originalNode26,originalNode27,originalNode28,originalNode29,originalNode30,originalNode31,originalNode32,originalNode33,originalNode34,coefficient5_alias,coefficient6_alias,coefficient2_alias,originalPrimitive2,primitiveNumerator2,primitiveDenominator2]
  simp only [originalCoefficient5,originalCoefficient6,originalCoefficient2,coefficientNumerator5,coefficientDenominator5,coefficientNumerator6,coefficientDenominator6,coefficientNumerator2,coefficientDenominator2]
  ring
#print axioms primitive_old_alias
theorem primitive_shifted_alias (v N Y Z : K) : originalNode23 v N Y Z = originalPrimitive2 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode13,originalNode14,originalNode15,originalNode17,originalNode18,originalNode19,originalNode21,originalNode22,originalNode23,coefficient5_alias,coefficient6_alias,coefficient2_alias,originalPrimitive2,primitiveNumerator2,primitiveDenominator2]
  simp only [originalCoefficient5,originalCoefficient6,originalCoefficient2,coefficientNumerator5,coefficientDenominator5,coefficientNumerator6,coefficientDenominator6,coefficientNumerator2,coefficientDenominator2]
  ring
#print axioms primitive_shifted_alias
theorem shape1_alias (v N Y Z : K) : originalNode4 v N Y Z = literalShape v N Y 1 := by
  simp only [originalNode4,literalShape,literalNumerator,literalDenominator,Matrix.cons_val,K811PhysicalSecondLocal08Data811.p8,K811PhysicalSecondLocal08Data811.p9]
  all_goals (congr 1 <;> ring)
#print axioms shape1_alias
theorem shape2_alias (v N Y Z : K) : originalNode7 v N Y Z = literalShape v N Y 2 := by
  simp only [originalNode7,literalShape,literalNumerator,literalDenominator,Matrix.cons_val,K811PhysicalSecondLocal08Data811.p18,K811PhysicalSecondLocal08Data811.p19]
  all_goals (congr 1 <;> ring)
#print axioms shape2_alias
theorem shape3_alias (v N Y Z : K) : originalNode10 v N Y Z = literalShape v N Y 3 := by
  simp only [originalNode10,literalShape,literalNumerator,literalDenominator,Matrix.cons_val,K811PhysicalSecondLocal08Data811.p28,K811PhysicalSecondLocal08Data811.p29]
  all_goals (congr 1 <;> ring)
#print axioms shape3_alias
theorem matrix_alias (v N Y Z : K) (h : Holonomic.PhysicalSecondSelectedM811.Data.Regular v N Y Z) : originalNode24 v N Y Z = Holonomic.PhysicalSecondSelectedM811.Data.named12 v N Y Z := by
  have hx : originalNode24 v N Y Z = Holonomic.PhysicalSecondSelectedM811.Data.value11 v N Y Z := by
    simp only [originalNode24,K811PhysicalSecondLocal08Data811.p51,K811PhysicalSecondLocal08Data811.p52,Holonomic.PhysicalSecondSelectedM811.Data.value11,Holonomic.PhysicalSecondSelectedM811.Data.numerator11,Holonomic.PhysicalSecondSelectedM811.Data.denominator11]
  rw [hx]
  exact Holonomic.PhysicalSecondSelectedM811.Bindings.binding12 v N Y Z h
#print axioms matrix_alias
end
end JonesRec.Skein.K811PhysicalLocal08SourceAliases
