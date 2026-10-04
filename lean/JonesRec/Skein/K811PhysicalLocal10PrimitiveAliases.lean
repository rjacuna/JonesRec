import JonesRec.Skein.K811PhysicalSecondLocal10Data811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Skein.K811PhysicalLocal10PrimitiveAliases
open JonesRec.Skein.K811PhysicalSecondLocal10Data811
open Holonomic.PhysicalSecondPrimitiveData811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem coefficient_node9 (v N Y Z : K) : originalNode9 v N Y Z = originalCoefficient0 v N Y Z := by
  simp only [originalNode9,p25,p26,originalCoefficient0,coefficientNumerator0,coefficientDenominator0]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node9
theorem coefficient_node13 (v N Y Z : K) : originalNode13 v N Y Z = originalCoefficient1 v N Y Z := by
  simp only [originalNode13,p28,p29,originalCoefficient1,coefficientNumerator1,coefficientDenominator1]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node13
theorem coefficient_node17 (v N Y Z : K) : originalNode17 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode17,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node17
theorem coefficient_node23 (v N Y Z : K) : originalNode23 v N Y Z = originalCoefficient3 v N Y Z := by
  simp only [originalNode23,p52,p53,originalCoefficient3,coefficientNumerator3,coefficientDenominator3]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node23
theorem coefficient_node26 (v N Y Z : K) : originalNode26 v N Y Z = originalCoefficient4 v N Y Z := by
  simp only [originalNode26,p55,p6,originalCoefficient4,coefficientNumerator4,coefficientDenominator4]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node26
theorem coefficient_node29 (v N Y Z : K) : originalNode29 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode29,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node29
theorem coefficient_node35 (v N Y Z : K) : originalNode35 v N Y Z = originalCoefficient5 v N Y Z := by
  simp only [originalNode35,p75,p76,originalCoefficient5,coefficientNumerator5,coefficientDenominator5]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node35
theorem coefficient_node38 (v N Y Z : K) : originalNode38 v N Y Z = originalCoefficient6 v N Y Z := by
  simp only [originalNode38,p78,p79,originalCoefficient6,coefficientNumerator6,coefficientDenominator6]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node38
theorem coefficient_node41 (v N Y Z : K) : originalNode41 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode41,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node41
theorem coefficient_node47 (v N Y Z : K) : originalNode47 v N Y Z = originalCoefficient7 v N Y Z := by
  simp only [originalNode47,p99,p100,originalCoefficient7,coefficientNumerator7,coefficientDenominator7]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node47
theorem coefficient_node50 (v N Y Z : K) : originalNode50 v N Y Z = originalCoefficient8 v N Y Z := by
  simp only [originalNode50,p102,p103,originalCoefficient8,coefficientNumerator8,coefficientDenominator8]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node50
theorem coefficient_node53 (v N Y Z : K) : originalNode53 v N Y Z = originalCoefficient9 v N Y Z := by
  simp only [originalNode53,p113,p114,originalCoefficient9,coefficientNumerator9,coefficientDenominator9]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node53
theorem coefficient_node57 (v N Y Z : K) : originalNode57 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode57,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node57
theorem primitive_node20 (v N Y Z : K) : originalNode20 v N Y Z = originalPrimitive0 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode10,originalNode11,originalNode12,originalNode14,originalNode15,originalNode16,originalNode18,originalNode19,originalNode20,coefficient_node9,coefficient_node13,coefficient_node17,originalPrimitive0,primitiveNumerator0,primitiveDenominator0]
  simp only [originalCoefficient0,coefficientNumerator0,coefficientDenominator0,originalCoefficient1,coefficientNumerator1,coefficientDenominator1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  ring
#print axioms primitive_node20
theorem primitive_node32 (v N Y Z : K) : originalNode32 v N Y Z = originalPrimitive1 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode10,originalNode14,originalNode24,originalNode25,originalNode27,originalNode28,originalNode30,originalNode31,originalNode32,coefficient_node23,coefficient_node26,coefficient_node29,originalPrimitive1,primitiveNumerator1,primitiveDenominator1]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient3,coefficientNumerator3,coefficientDenominator3,originalCoefficient4,coefficientNumerator4,coefficientDenominator4]
  ring
#print axioms primitive_node32
theorem primitive_node44 (v N Y Z : K) : originalNode44 v N Y Z = originalPrimitive2 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode10,originalNode14,originalNode36,originalNode37,originalNode39,originalNode40,originalNode42,originalNode43,originalNode44,coefficient_node35,coefficient_node38,coefficient_node41,originalPrimitive2,primitiveNumerator2,primitiveDenominator2]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient5,coefficientNumerator5,coefficientDenominator5,originalCoefficient6,coefficientNumerator6,coefficientDenominator6]
  ring
#print axioms primitive_node44
theorem primitive_node60 (v N Y Z : K) : originalNode60 v N Y Z = originalPrimitive3 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode10,originalNode14,originalNode48,originalNode49,originalNode51,originalNode52,originalNode54,originalNode55,originalNode56,originalNode58,originalNode59,originalNode60,coefficient_node47,coefficient_node50,coefficient_node53,coefficient_node57,originalPrimitive3,primitiveNumerator3,primitiveDenominator3]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient7,coefficientNumerator7,coefficientDenominator7,originalCoefficient8,coefficientNumerator8,coefficientDenominator8,originalCoefficient9,coefficientNumerator9,coefficientDenominator9]
  ring
#print axioms primitive_node60
theorem primitive_node74 (v N Y Z : K) : originalNode74 v N Y Z = originalPrimitive3 v N Y Z := by
  simp only [originalNode0,originalNode63,originalNode64,originalNode65,originalNode66,originalNode67,originalNode68,originalNode69,originalNode70,originalNode71,originalNode72,originalNode73,originalNode74,coefficient_node47,coefficient_node50,coefficient_node53,coefficient_node57,originalPrimitive3,primitiveNumerator3,primitiveDenominator3]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient7,coefficientNumerator7,coefficientDenominator7,originalCoefficient8,coefficientNumerator8,coefficientDenominator8,originalCoefficient9,coefficientNumerator9,coefficientDenominator9]
  ring
#print axioms primitive_node74
end
end JonesRec.Skein.K811PhysicalLocal10PrimitiveAliases
