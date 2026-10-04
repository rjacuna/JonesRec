import JonesRec.Skein.K811PhysicalSecondLocal42Data811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Skein.K811PhysicalLocal42PrimitiveAliases
open JonesRec.Skein.K811PhysicalSecondLocal42Data811
open Holonomic.PhysicalSecondPrimitiveData811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem coefficient_node9 (v N Y Z : K) : originalNode9 v N Y Z = originalCoefficient15 v N Y Z := by
  simp only [originalNode9,p25,p26,originalCoefficient15,coefficientNumerator15,coefficientDenominator15]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node9
theorem coefficient_node13 (v N Y Z : K) : originalNode13 v N Y Z = originalCoefficient16 v N Y Z := by
  simp only [originalNode13,p28,p29,originalCoefficient16,coefficientNumerator16,coefficientDenominator16]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node13
theorem coefficient_node17 (v N Y Z : K) : originalNode17 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode17,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node17
theorem coefficient_node23 (v N Y Z : K) : originalNode23 v N Y Z = originalCoefficient29 v N Y Z := by
  simp only [originalNode23,p52,p53,originalCoefficient29,coefficientNumerator29,coefficientDenominator29]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node23
theorem coefficient_node26 (v N Y Z : K) : originalNode26 v N Y Z = originalCoefficient30 v N Y Z := by
  simp only [originalNode26,p55,p56,originalCoefficient30,coefficientNumerator30,coefficientDenominator30]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node26
theorem coefficient_node29 (v N Y Z : K) : originalNode29 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode29,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node29
theorem coefficient_node35 (v N Y Z : K) : originalNode35 v N Y Z = originalCoefficient31 v N Y Z := by
  simp only [originalNode35,p76,p76part0,p76part1,p76part2,p76part3,p77,p77part0,p77part1,p77part2,originalCoefficient31,coefficientNumerator31,coefficientNumerator31part0,coefficientNumerator31part1,coefficientNumerator31part2,coefficientNumerator31part3,coefficientDenominator31,coefficientDenominator31part0,coefficientDenominator31part1,coefficientDenominator31part2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node35
theorem coefficient_node38 (v N Y Z : K) : originalNode38 v N Y Z = originalCoefficient32 v N Y Z := by
  simp only [originalNode38,p79,p79part0,p79part1,p79part2,p79part3,p80,p80part0,p80part1,p80part2,originalCoefficient32,coefficientNumerator32,coefficientNumerator32part0,coefficientNumerator32part1,coefficientNumerator32part2,coefficientNumerator32part3,coefficientDenominator32,coefficientDenominator32part0,coefficientDenominator32part1,coefficientDenominator32part2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node38
theorem coefficient_node41 (v N Y Z : K) : originalNode41 v N Y Z = originalCoefficient33 v N Y Z := by
  simp only [originalNode41,p93,p93part0,p93part1,p93part2,p94,p94part0,p94part1,p94part2,originalCoefficient33,coefficientNumerator33,coefficientNumerator33part0,coefficientNumerator33part1,coefficientNumerator33part2,coefficientDenominator33,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node41
theorem coefficient_node45 (v N Y Z : K) : originalNode45 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode45,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node45
theorem primitive_node20 (v N Y Z : K) : originalNode20 v N Y Z = originalPrimitive6 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode10,originalNode11,originalNode12,originalNode14,originalNode15,originalNode16,originalNode18,originalNode19,originalNode20,coefficient_node9,coefficient_node13,coefficient_node17,originalPrimitive6,primitiveNumerator6,primitiveDenominator6]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient15,coefficientNumerator15,coefficientDenominator15,originalCoefficient16,coefficientNumerator16,coefficientDenominator16]
  ring
#print axioms primitive_node20
theorem primitive_node32 (v N Y Z : K) : originalNode32 v N Y Z = originalPrimitive12 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode10,originalNode14,originalNode24,originalNode25,originalNode27,originalNode28,originalNode30,originalNode31,originalNode32,coefficient_node23,coefficient_node26,coefficient_node29,originalPrimitive12,primitiveNumerator12,primitiveDenominator12]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient29,coefficientNumerator29,coefficientDenominator29,originalCoefficient30,coefficientNumerator30,coefficientDenominator30]
  ring
#print axioms primitive_node32
theorem primitive_node48 (v N Y Z : K) : originalNode48 v N Y Z = originalPrimitive13 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode10,originalNode14,originalNode36,originalNode37,originalNode39,originalNode40,originalNode42,originalNode43,originalNode44,originalNode46,originalNode47,originalNode48,coefficient_node35,coefficient_node38,coefficient_node41,coefficient_node45,originalPrimitive13,primitiveNumerator13,primitiveDenominator13]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient31,coefficientNumerator31,coefficientNumerator31part0,coefficientNumerator31part1,coefficientNumerator31part2,coefficientNumerator31part3,coefficientDenominator31,coefficientDenominator31part0,coefficientDenominator31part1,coefficientDenominator31part2,originalCoefficient32,coefficientNumerator32,coefficientNumerator32part0,coefficientNumerator32part1,coefficientNumerator32part2,coefficientNumerator32part3,coefficientDenominator32,coefficientDenominator32part0,coefficientDenominator32part1,coefficientDenominator32part2,originalCoefficient33,coefficientNumerator33,coefficientNumerator33part0,coefficientNumerator33part1,coefficientNumerator33part2,coefficientDenominator33,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2]
  ring
#print axioms primitive_node48
theorem primitive_node62 (v N Y Z : K) : originalNode62 v N Y Z = originalPrimitive13 v N Y Z := by
  simp only [originalNode0,originalNode51,originalNode52,originalNode53,originalNode54,originalNode55,originalNode56,originalNode57,originalNode58,originalNode59,originalNode60,originalNode61,originalNode62,coefficient_node35,coefficient_node38,coefficient_node41,coefficient_node45,originalPrimitive13,primitiveNumerator13,primitiveDenominator13]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient31,coefficientNumerator31,coefficientNumerator31part0,coefficientNumerator31part1,coefficientNumerator31part2,coefficientNumerator31part3,coefficientDenominator31,coefficientDenominator31part0,coefficientDenominator31part1,coefficientDenominator31part2,originalCoefficient32,coefficientNumerator32,coefficientNumerator32part0,coefficientNumerator32part1,coefficientNumerator32part2,coefficientNumerator32part3,coefficientDenominator32,coefficientDenominator32part0,coefficientDenominator32part1,coefficientDenominator32part2,originalCoefficient33,coefficientNumerator33,coefficientNumerator33part0,coefficientNumerator33part1,coefficientNumerator33part2,coefficientDenominator33,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2]
  ring
#print axioms primitive_node62
end
end JonesRec.Skein.K811PhysicalLocal42PrimitiveAliases
