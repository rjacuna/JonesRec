import JonesRec.Skein.K811PhysicalSecondLocal22Data811
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Skein.K811PhysicalLocal22PrimitiveAliases
open JonesRec.Skein.K811PhysicalSecondLocal22Data811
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
theorem coefficient_node26 (v N Y Z : K) : originalNode26 v N Y Z = originalCoefficient17 v N Y Z := by
  simp only [originalNode26,p61,p62,originalCoefficient17,coefficientNumerator17,coefficientDenominator17]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node26
theorem coefficient_node29 (v N Y Z : K) : originalNode29 v N Y Z = originalCoefficient18 v N Y Z := by
  simp only [originalNode29,p64,p65,originalCoefficient18,coefficientNumerator18,coefficientDenominator18]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node29
theorem coefficient_node32 (v N Y Z : K) : originalNode32 v N Y Z = originalCoefficient2 v N Y Z := by
  simp only [originalNode32,p1,p1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  all_goals (congr 1 <;> ring)
#print axioms coefficient_node32
theorem primitive_node23 (v N Y Z : K) : originalNode23 v N Y Z = originalPrimitive0 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode13,originalNode14,originalNode15,originalNode17,originalNode18,originalNode19,originalNode21,originalNode22,originalNode23,coefficient_node12,coefficient_node16,coefficient_node20,originalPrimitive0,primitiveNumerator0,primitiveDenominator0]
  simp only [originalCoefficient0,coefficientNumerator0,coefficientDenominator0,originalCoefficient1,coefficientNumerator1,coefficientDenominator1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2]
  ring
#print axioms primitive_node23
theorem primitive_node35 (v N Y Z : K) : originalNode35 v N Y Z = originalPrimitive7 v N (v^2*Y) Z := by
  simp only [originalNode0,originalNode13,originalNode17,originalNode27,originalNode28,originalNode30,originalNode31,originalNode33,originalNode34,originalNode35,coefficient_node32,coefficient_node26,coefficient_node29,originalPrimitive7,primitiveNumerator7,primitiveDenominator7]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient17,coefficientNumerator17,coefficientDenominator17,originalCoefficient18,coefficientNumerator18,coefficientDenominator18]
  ring
#print axioms primitive_node35
theorem primitive_node46 (v N Y Z : K) : originalNode46 v N Y Z = originalPrimitive7 v N Y Z := by
  simp only [originalNode0,originalNode38,originalNode39,originalNode40,originalNode41,originalNode42,originalNode43,originalNode44,originalNode45,originalNode46,coefficient_node32,coefficient_node26,coefficient_node29,originalPrimitive7,primitiveNumerator7,primitiveDenominator7]
  simp only [originalCoefficient2,coefficientNumerator2,coefficientDenominator2,originalCoefficient17,coefficientNumerator17,coefficientDenominator17,originalCoefficient18,coefficientNumerator18,coefficientDenominator18]
  ring
#print axioms primitive_node46
end
end JonesRec.Skein.K811PhysicalLocal22PrimitiveAliases
