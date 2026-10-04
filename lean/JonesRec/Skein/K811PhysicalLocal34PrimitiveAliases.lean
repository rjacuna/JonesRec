import JonesRec.Skein.K811PhysicalSecondLocal34Data811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Skein.K811PhysicalLocal34PrimitiveAliases
open JonesRec.Skein.K811PhysicalSecondLocal34Data811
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
theorem coefficient_node23 (v N Y Z : K) : originalNode23 v N Y Z = originalCoefficient17 v N Y Z := by
  simp only [originalNode23,p52,p53,originalCoefficient17,coefficientNumerator17,coefficientDenominator17]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node23
theorem coefficient_node26 (v N Y Z : K) : originalNode26 v N Y Z = originalCoefficient18 v N Y Z := by
  simp only [originalNode26,p55,p56,originalCoefficient18,coefficientNumerator18,coefficientDenominator18]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node26
theorem coefficient_node29 (v N Y Z : K) : originalNode29 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode29,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node29
theorem coefficient_node35 (v N Y Z : K) : originalNode35 v N Y Z = originalCoefficient10 v N Y Z := by
  simp only [originalNode35,p78,p79,originalCoefficient10,coefficientNumerator10,coefficientDenominator10]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node35
theorem coefficient_node38 (v N Y Z : K) : originalNode38 v N Y Z = originalCoefficient11 v N Y Z := by
  simp only [originalNode38,p81,p82,originalCoefficient11,coefficientNumerator11,coefficientDenominator11]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node38
theorem coefficient_node41 (v N Y Z : K) : originalNode41 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode41,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node41
theorem coefficient_node47 (v N Y Z : K) : originalNode47 v N Y Z = originalCoefficient12 v N Y Z := by
  simp only [originalNode47,p102,p103,originalCoefficient12,coefficientNumerator12,coefficientDenominator12]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node47
theorem coefficient_node50 (v N Y Z : K) : originalNode50 v N Y Z = originalCoefficient24 v N Y Z := by
  simp only [originalNode50,p105,p106,originalCoefficient24,coefficientNumerator24,coefficientDenominator24]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node50
theorem coefficient_node53 (v N Y Z : K) : originalNode53 v N Y Z = originalCoefficient25 v N Y Z := by
  simp only [originalNode53,p118,p119,originalCoefficient25,coefficientNumerator25,coefficientDenominator25]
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
theorem primitive_node32 (v N Y Z : K) : originalNode32 v N Y Z = originalPrimitive7 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode10,originalNode14,originalNode24,originalNode25,originalNode27,originalNode28,originalNode30,originalNode31,originalNode32,coefficient_node23,coefficient_node26,coefficient_node29,originalPrimitive7,primitiveNumerator7,primitiveDenominator7]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient17,coefficientNumerator17,coefficientDenominator17,originalCoefficient18,coefficientNumerator18,coefficientDenominator18]
  ring
#print axioms primitive_node32
theorem primitive_node44 (v N Y Z : K) : originalNode44 v N Y Z = originalPrimitive4 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode10,originalNode14,originalNode36,originalNode37,originalNode39,originalNode40,originalNode42,originalNode43,originalNode44,coefficient_node35,coefficient_node38,coefficient_node41,originalPrimitive4,primitiveNumerator4,primitiveDenominator4]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient10,coefficientNumerator10,coefficientDenominator10,originalCoefficient11,coefficientNumerator11,coefficientDenominator11]
  ring
#print axioms primitive_node44
theorem primitive_node60 (v N Y Z : K) : originalNode60 v N Y Z = originalPrimitive10 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode10,originalNode14,originalNode48,originalNode49,originalNode51,originalNode52,originalNode54,originalNode55,originalNode56,originalNode58,originalNode59,originalNode60,coefficient_node47,coefficient_node50,coefficient_node53,coefficient_node57,originalPrimitive10,primitiveNumerator10,primitiveDenominator10]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient12,coefficientNumerator12,coefficientDenominator12,originalCoefficient24,coefficientNumerator24,coefficientDenominator24,originalCoefficient25,coefficientNumerator25,coefficientDenominator25]
  ring
#print axioms primitive_node60
theorem primitive_node74 (v N Y Z : K) : originalNode74 v N Y Z = originalPrimitive10 v N Y Z := by
  simp only [originalNode0,originalNode63,originalNode64,originalNode65,originalNode66,originalNode67,originalNode68,originalNode69,originalNode70,originalNode71,originalNode72,originalNode73,originalNode74,coefficient_node47,coefficient_node50,coefficient_node53,coefficient_node57,originalPrimitive10,primitiveNumerator10,primitiveDenominator10]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient12,coefficientNumerator12,coefficientDenominator12,originalCoefficient24,coefficientNumerator24,coefficientDenominator24,originalCoefficient25,coefficientNumerator25,coefficientDenominator25]
  ring
#print axioms primitive_node74
end
end JonesRec.Skein.K811PhysicalLocal34PrimitiveAliases
