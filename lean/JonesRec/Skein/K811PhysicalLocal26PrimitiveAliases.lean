import JonesRec.Skein.K811PhysicalSecondLocal26Data811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Skein.K811PhysicalLocal26PrimitiveAliases
open JonesRec.Skein.K811PhysicalSecondLocal26Data811
open Holonomic.PhysicalSecondPrimitiveData811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem coefficient_node8 (v N Y Z : K) : originalNode8 v N Y Z = originalCoefficient0 v N Y Z := by
  simp only [originalNode8,p22,p23,originalCoefficient0,coefficientNumerator0,coefficientDenominator0]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node8
theorem coefficient_node12 (v N Y Z : K) : originalNode12 v N Y Z = originalCoefficient1 v N Y Z := by
  simp only [originalNode12,p25,p26,originalCoefficient1,coefficientNumerator1,coefficientDenominator1]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node12
theorem coefficient_node16 (v N Y Z : K) : originalNode16 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode16,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node16
theorem coefficient_node22 (v N Y Z : K) : originalNode22 v N Y Z = originalCoefficient15 v N Y Z := by
  simp only [originalNode22,p48,p49,originalCoefficient15,coefficientNumerator15,coefficientDenominator15]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node22
theorem coefficient_node25 (v N Y Z : K) : originalNode25 v N Y Z = originalCoefficient16 v N Y Z := by
  simp only [originalNode25,p51,p52,originalCoefficient16,coefficientNumerator16,coefficientDenominator16]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node25
theorem coefficient_node28 (v N Y Z : K) : originalNode28 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode28,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node28
theorem coefficient_node34 (v N Y Z : K) : originalNode34 v N Y Z = originalCoefficient19 v N Y Z := by
  simp only [originalNode34,p69,p70,originalCoefficient19,coefficientNumerator19,coefficientDenominator19]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node34
theorem coefficient_node37 (v N Y Z : K) : originalNode37 v N Y Z = originalCoefficient20 v N Y Z := by
  simp only [originalNode37,p72,p73,originalCoefficient20,coefficientNumerator20,coefficientDenominator20]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node37
theorem coefficient_node40 (v N Y Z : K) : originalNode40 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode40,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node40
theorem primitive_node19 (v N Y Z : K) : originalNode19 v N Y Z = originalPrimitive0 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode9,originalNode10,originalNode11,originalNode13,originalNode14,originalNode15,originalNode17,originalNode18,originalNode19,coefficient_node8,coefficient_node12,coefficient_node16,originalPrimitive0,primitiveNumerator0,primitiveDenominator0]
  simp only [originalCoefficient0,coefficientNumerator0,coefficientDenominator0,originalCoefficient1,coefficientNumerator1,coefficientDenominator1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  ring
#print axioms primitive_node19
theorem primitive_node31 (v N Y Z : K) : originalNode31 v N Y Z = originalPrimitive6 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode9,originalNode13,originalNode23,originalNode24,originalNode26,originalNode27,originalNode29,originalNode30,originalNode31,coefficient_node22,coefficient_node25,coefficient_node28,originalPrimitive6,primitiveNumerator6,primitiveDenominator6]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient15,coefficientNumerator15,coefficientDenominator15,originalCoefficient16,coefficientNumerator16,coefficientDenominator16]
  ring
#print axioms primitive_node31
theorem primitive_node43 (v N Y Z : K) : originalNode43 v N Y Z = originalPrimitive8 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode9,originalNode13,originalNode35,originalNode36,originalNode38,originalNode39,originalNode41,originalNode42,originalNode43,coefficient_node34,coefficient_node37,coefficient_node40,originalPrimitive8,primitiveNumerator8,primitiveDenominator8]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient19,coefficientNumerator19,coefficientDenominator19,originalCoefficient20,coefficientNumerator20,coefficientDenominator20]
  ring
#print axioms primitive_node43
theorem primitive_node54 (v N Y Z : K) : originalNode54 v N Y Z = originalPrimitive8 v N Y Z := by
  simp only [originalNode0,originalNode46,originalNode47,originalNode48,originalNode49,originalNode50,originalNode51,originalNode52,originalNode53,originalNode54,coefficient_node34,coefficient_node37,coefficient_node40,originalPrimitive8,primitiveNumerator8,primitiveDenominator8]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient19,coefficientNumerator19,coefficientDenominator19,originalCoefficient20,coefficientNumerator20,coefficientDenominator20]
  ring
#print axioms primitive_node54
end
end JonesRec.Skein.K811PhysicalLocal26PrimitiveAliases
