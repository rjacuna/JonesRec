import JonesRec.Skein.K811PhysicalInteriorModel
import JonesRec.Skein.K811PhysicalSecondLocal26Assembly811
import JonesRec.Skein.K811PhysicalLocal26PrimitiveAliases
import JonesRec.Skein.K811PhysicalLocal26RemainingAliases
namespace JonesRec.Skein.K811PhysicalInteriorClass26
open K811PhysicalInteriorModel
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem source_transport (v N Y Z : K) : (∑ i : Fin 7, JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalSignedTerms v N Y Z i) = classResidual26 v N Y Z := by
  simp only [JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalSignedTerms,Fin.sum_univ_succ,Matrix.cons_val_succ,Matrix.cons_val_zero]
  all_goals simp only [K811PhysicalLocal26PrimitiveAliases.primitive_node19,K811PhysicalLocal26PrimitiveAliases.primitive_node31,K811PhysicalLocal26PrimitiveAliases.primitive_node43,K811PhysicalLocal26PrimitiveAliases.primitive_node54,K811PhysicalLocal26RemainingAliases.leaf_node2,K811PhysicalLocal26RemainingAliases.leaf_node3,K811PhysicalLocal26RemainingAliases.leaf_node5,K811PhysicalLocal26RemainingAliases.leaf_node6,K811PhysicalLocal26RemainingAliases.leaf_node20,K811PhysicalLocal26RemainingAliases.leaf_node32,K811PhysicalLocal26RemainingAliases.leaf_node44,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode0,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode1,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode4,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode7,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode9,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode10,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode11,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode13,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode14,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode15,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode17,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode18,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode21,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode23,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode24,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode26,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode27,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode29,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode30,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode33,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode35,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode36,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode38,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode39,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode41,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode42,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode45,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode46,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode47,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode48,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode49,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode50,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode51,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode52,JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode53]
  all_goals simp only [classResidual26,q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20]
  all_goals ring
#print axioms source_transport
variable [Algebra ℚ K]
theorem actual_source_zero (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) : classResidual26 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0 := by
  rw [← source_transport]
  exact JonesRec.Skein.K811PhysicalSecondLocal26Assembly811.literal_coefficient_at v hv n k2 k3 hk
#print axioms actual_source_zero
end
end JonesRec.Skein.K811PhysicalInteriorClass26
