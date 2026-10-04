import JonesRec.Skein.K811PhysicalSecondLocal12Data811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Skein.K811PhysicalLocal12PrimitiveAliases
open JonesRec.Skein.K811PhysicalSecondLocal12Data811
open Holonomic.PhysicalSecondPrimitiveData811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem coefficient_node12 (v N Y Z : K) : originalNode12 v N Y Z = originalCoefficient10 v N Y Z := by
  simp only [originalNode12,p35,p36,originalCoefficient10,coefficientNumerator10,coefficientDenominator10]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node12
theorem coefficient_node16 (v N Y Z : K) : originalNode16 v N Y Z = originalCoefficient11 v N Y Z := by
  simp only [originalNode16,p38,p39,originalCoefficient11,coefficientNumerator11,coefficientDenominator11]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node16
theorem coefficient_node20 (v N Y Z : K) : originalNode20 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode20,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node20
theorem primitive_node23 (v N Y Z : K) : originalNode23 v N Y Z = originalPrimitive4 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode13,originalNode14,originalNode15,originalNode17,originalNode18,originalNode19,originalNode21,originalNode22,originalNode23,coefficient_node12,coefficient_node16,coefficient_node20,originalPrimitive4,primitiveNumerator4,primitiveDenominator4]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient10,coefficientNumerator10,coefficientDenominator10,originalCoefficient11,coefficientNumerator11,coefficientDenominator11]
  ring
#print axioms primitive_node23
theorem primitive_node34 (v N Y Z : K) : originalNode34 v N Y Z = originalPrimitive4 v N Y Z := by
  simp only [originalNode0,originalNode26,originalNode27,originalNode28,originalNode29,originalNode30,originalNode31,originalNode32,originalNode33,originalNode34,coefficient_node12,coefficient_node16,coefficient_node20,originalPrimitive4,primitiveNumerator4,primitiveDenominator4]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient10,coefficientNumerator10,coefficientDenominator10,originalCoefficient11,coefficientNumerator11,coefficientDenominator11]
  ring
#print axioms primitive_node34
end
end JonesRec.Skein.K811PhysicalLocal12PrimitiveAliases
