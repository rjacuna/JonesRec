import JonesRec.Skein.K811PhysicalSecondLocal18Data811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Skein.K811PhysicalLocal18PrimitiveAliases
open JonesRec.Skein.K811PhysicalSecondLocal18Data811
open Holonomic.PhysicalSecondPrimitiveData811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem coefficient_node12 (v N Y Z : K) : originalNode12 v N Y Z = originalCoefficient0 v N Y Z := by
  simp only [originalNode12,p35,p36,originalCoefficient0,coefficientNumerator0,coefficientDenominator0]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node12
theorem coefficient_node16 (v N Y Z : K) : originalNode16 v N Y Z = originalCoefficient1 v N Y Z := by
  simp only [originalNode16,p38,p39,originalCoefficient1,coefficientNumerator1,coefficientDenominator1]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node16
theorem coefficient_node20 (v N Y Z : K) : originalNode20 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode20,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node20
theorem coefficient_node26 (v N Y Z : K) : originalNode26 v N Y Z = originalCoefficient15 v N Y Z := by
  simp only [originalNode26,p61,p62,originalCoefficient15,coefficientNumerator15,coefficientDenominator15]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node26
theorem coefficient_node29 (v N Y Z : K) : originalNode29 v N Y Z = originalCoefficient16 v N Y Z := by
  simp only [originalNode29,p64,p65,originalCoefficient16,coefficientNumerator16,coefficientDenominator16]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node29
theorem coefficient_node32 (v N Y Z : K) : originalNode32 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode32,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node32
theorem coefficient_node38 (v N Y Z : K) : originalNode38 v N Y Z = originalCoefficient17 v N Y Z := by
  simp only [originalNode38,p86,p87,originalCoefficient17,coefficientNumerator17,coefficientDenominator17]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node38
theorem coefficient_node41 (v N Y Z : K) : originalNode41 v N Y Z = originalCoefficient18 v N Y Z := by
  simp only [originalNode41,p89,p90,originalCoefficient18,coefficientNumerator18,coefficientDenominator18]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node41
theorem coefficient_node44 (v N Y Z : K) : originalNode44 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode44,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node44
theorem coefficient_node50 (v N Y Z : K) : originalNode50 v N Y Z = originalCoefficient19 v N Y Z := by
  simp only [originalNode50,p113,p114,originalCoefficient19,coefficientNumerator19,coefficientDenominator19]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node50
theorem coefficient_node53 (v N Y Z : K) : originalNode53 v N Y Z = originalCoefficient20 v N Y Z := by
  simp only [originalNode53,p116,p117,originalCoefficient20,coefficientNumerator20,coefficientDenominator20]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node53
theorem coefficient_node56 (v N Y Z : K) : originalNode56 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode56,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node56
theorem primitive_node23 (v N Y Z : K) : originalNode23 v N Y Z = originalPrimitive0 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode13,originalNode14,originalNode15,originalNode17,originalNode18,originalNode19,originalNode21,originalNode22,originalNode23,coefficient_node12,coefficient_node16,coefficient_node20,originalPrimitive0,primitiveNumerator0,primitiveDenominator0]
  simp only [originalCoefficient0,coefficientNumerator0,coefficientDenominator0,originalCoefficient1,coefficientNumerator1,coefficientDenominator1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  ring
#print axioms primitive_node23
theorem primitive_node35 (v N Y Z : K) : originalNode35 v N Y Z = originalPrimitive6 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode13,originalNode17,originalNode27,originalNode28,originalNode30,originalNode31,originalNode33,originalNode34,originalNode35,coefficient_node32,coefficient_node26,coefficient_node29,originalPrimitive6,primitiveNumerator6,primitiveDenominator6]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient15,coefficientNumerator15,coefficientDenominator15,originalCoefficient16,coefficientNumerator16,coefficientDenominator16]
  ring
#print axioms primitive_node35
theorem primitive_node47 (v N Y Z : K) : originalNode47 v N Y Z = originalPrimitive7 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode13,originalNode17,originalNode39,originalNode40,originalNode42,originalNode43,originalNode45,originalNode46,originalNode47,coefficient_node38,coefficient_node41,coefficient_node44,originalPrimitive7,primitiveNumerator7,primitiveDenominator7]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient17,coefficientNumerator17,coefficientDenominator17,originalCoefficient18,coefficientNumerator18,coefficientDenominator18]
  ring
#print axioms primitive_node47
theorem primitive_node59 (v N Y Z : K) : originalNode59 v N Y Z = originalPrimitive8 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode13,originalNode17,originalNode51,originalNode52,originalNode54,originalNode55,originalNode57,originalNode58,originalNode59,coefficient_node50,coefficient_node53,coefficient_node56,originalPrimitive8,primitiveNumerator8,primitiveDenominator8]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient19,coefficientNumerator19,coefficientDenominator19,originalCoefficient20,coefficientNumerator20,coefficientDenominator20]
  ring
#print axioms primitive_node59
theorem primitive_node69 (v N Y Z : K) : originalNode69 v N Y Z = originalPrimitive6 v N Y Z := by
  simp only [originalNode0,originalNode61,originalNode62,originalNode63,originalNode64,originalNode65,originalNode66,originalNode67,originalNode68,originalNode69,coefficient_node32,coefficient_node26,coefficient_node29,originalPrimitive6,primitiveNumerator6,primitiveDenominator6]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient15,coefficientNumerator15,coefficientDenominator15,originalCoefficient16,coefficientNumerator16,coefficientDenominator16]
  ring
#print axioms primitive_node69
end
end JonesRec.Skein.K811PhysicalLocal18PrimitiveAliases
