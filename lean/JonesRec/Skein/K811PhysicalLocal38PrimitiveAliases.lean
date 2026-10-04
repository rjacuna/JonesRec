import JonesRec.Skein.K811PhysicalSecondLocal38Data811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Skein.K811PhysicalLocal38PrimitiveAliases
open JonesRec.Skein.K811PhysicalSecondLocal38Data811
open Holonomic.PhysicalSecondPrimitiveData811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem coefficient_node2 (v N Y Z : K) : originalNode2 v N Y Z = originalCoefficient0 v N Y Z := by
  simp only [originalNode2,p2,p3,originalCoefficient0,coefficientNumerator0,coefficientDenominator0]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node2
theorem coefficient_node6 (v N Y Z : K) : originalNode6 v N Y Z = originalCoefficient1 v N Y Z := by
  simp only [originalNode6,p5,p6,originalCoefficient1,coefficientNumerator1,coefficientDenominator1]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node6
theorem coefficient_node10 (v N Y Z : K) : originalNode10 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode10,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node10
theorem coefficient_node16 (v N Y Z : K) : originalNode16 v N Y Z = originalCoefficient15 v N Y Z := by
  simp only [originalNode16,p29,p30,originalCoefficient15,coefficientNumerator15,coefficientDenominator15]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node16
theorem coefficient_node19 (v N Y Z : K) : originalNode19 v N Y Z = originalCoefficient16 v N Y Z := by
  simp only [originalNode19,p32,p33,originalCoefficient16,coefficientNumerator16,coefficientDenominator16]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node19
theorem coefficient_node22 (v N Y Z : K) : originalNode22 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode22,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node22
theorem coefficient_node28 (v N Y Z : K) : originalNode28 v N Y Z = originalCoefficient19 v N Y Z := by
  simp only [originalNode28,p50,p51,originalCoefficient19,coefficientNumerator19,coefficientDenominator19]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node28
theorem coefficient_node31 (v N Y Z : K) : originalNode31 v N Y Z = originalCoefficient20 v N Y Z := by
  simp only [originalNode31,p53,p54,originalCoefficient20,coefficientNumerator20,coefficientDenominator20]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node31
theorem coefficient_node34 (v N Y Z : K) : originalNode34 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode34,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node34
theorem coefficient_node40 (v N Y Z : K) : originalNode40 v N Y Z = originalCoefficient26 v N Y Z := by
  simp only [originalNode40,p75,p76,originalCoefficient26,coefficientNumerator26,coefficientDenominator26]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node40
theorem coefficient_node43 (v N Y Z : K) : originalNode43 v N Y Z = originalCoefficient27 v N Y Z := by
  simp only [originalNode43,p78,p79,originalCoefficient27,coefficientNumerator27,coefficientDenominator27]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node43
theorem coefficient_node46 (v N Y Z : K) : originalNode46 v N Y Z = originalCoefficient28 v N Y Z := by
  simp only [originalNode46,p88,p89,originalCoefficient28,coefficientNumerator28,coefficientDenominator28]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node46
theorem coefficient_node50 (v N Y Z : K) : originalNode50 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode50,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node50
theorem primitive_node13 (v N Y Z : K) : originalNode13 v N Y Z = originalPrimitive0 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode3,originalNode4,originalNode5,originalNode7,originalNode8,originalNode9,originalNode11,originalNode12,originalNode13,coefficient_node2,coefficient_node6,coefficient_node10,originalPrimitive0,primitiveNumerator0,primitiveDenominator0]
  simp only [originalCoefficient0,coefficientNumerator0,coefficientDenominator0,originalCoefficient1,coefficientNumerator1,coefficientDenominator1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  ring
#print axioms primitive_node13
theorem primitive_node25 (v N Y Z : K) : originalNode25 v N Y Z = originalPrimitive6 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode3,originalNode7,originalNode17,originalNode18,originalNode20,originalNode21,originalNode23,originalNode24,originalNode25,coefficient_node16,coefficient_node19,coefficient_node22,originalPrimitive6,primitiveNumerator6,primitiveDenominator6]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient15,coefficientNumerator15,coefficientDenominator15,originalCoefficient16,coefficientNumerator16,coefficientDenominator16]
  ring
#print axioms primitive_node25
theorem primitive_node37 (v N Y Z : K) : originalNode37 v N Y Z = originalPrimitive8 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode3,originalNode7,originalNode29,originalNode30,originalNode32,originalNode33,originalNode35,originalNode36,originalNode37,coefficient_node34,coefficient_node28,coefficient_node31,originalPrimitive8,primitiveNumerator8,primitiveDenominator8]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient19,coefficientNumerator19,coefficientDenominator19,originalCoefficient20,coefficientNumerator20,coefficientDenominator20]
  ring
#print axioms primitive_node37
theorem primitive_node53 (v N Y Z : K) : originalNode53 v N Y Z = originalPrimitive11 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode3,originalNode7,originalNode41,originalNode42,originalNode44,originalNode45,originalNode47,originalNode48,originalNode49,originalNode51,originalNode52,originalNode53,coefficient_node40,coefficient_node43,coefficient_node46,coefficient_node50,originalPrimitive11,primitiveNumerator11,primitiveDenominator11]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient26,coefficientNumerator26,coefficientDenominator26,originalCoefficient27,coefficientNumerator27,coefficientDenominator27,originalCoefficient28,coefficientNumerator28,coefficientDenominator28]
  ring
#print axioms primitive_node53
theorem primitive_node67 (v N Y Z : K) : originalNode67 v N Y Z = originalPrimitive11 v N Y Z := by
  simp only [originalNode0,originalNode56,originalNode57,originalNode58,originalNode59,originalNode60,originalNode61,originalNode62,originalNode63,originalNode64,originalNode65,originalNode66,originalNode67,coefficient_node40,coefficient_node43,coefficient_node46,coefficient_node50,originalPrimitive11,primitiveNumerator11,primitiveDenominator11]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient26,coefficientNumerator26,coefficientDenominator26,originalCoefficient27,coefficientNumerator27,coefficientDenominator27,originalCoefficient28,coefficientNumerator28,coefficientDenominator28]
  ring
#print axioms primitive_node67
end
end JonesRec.Skein.K811PhysicalLocal38PrimitiveAliases
