import JonesRec.Skein.K811PhysicalInteriorModel
import JonesRec.Holonomic.PhysicalSecondLocal06Assembly811
import JonesRec.Skein.K811PhysicalLocal06PrimitiveAliases
import JonesRec.Skein.K811PhysicalLocal06RemainingAliases
namespace JonesRec.Skein.K811PhysicalInteriorClass06
open K811PhysicalInteriorModel
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem source_transport (v N Y Z : K) : (∑ i : Fin 7, JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalSignedTerms v N Y Z i) = classResidual06 v N Y Z := by
  simp only [JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalSignedTerms,Fin.sum_univ_succ,Matrix.cons_val_succ,Matrix.cons_val_zero]
  all_goals simp only [K811PhysicalLocal06PrimitiveAliases.primitive_node23,K811PhysicalLocal06PrimitiveAliases.primitive_node35,K811PhysicalLocal06PrimitiveAliases.primitive_node46,K811PhysicalLocal06RemainingAliases.leaf_node2,K811PhysicalLocal06RemainingAliases.leaf_node3,K811PhysicalLocal06RemainingAliases.leaf_node4,K811PhysicalLocal06RemainingAliases.leaf_node6,K811PhysicalLocal06RemainingAliases.leaf_node7,K811PhysicalLocal06RemainingAliases.leaf_node9,K811PhysicalLocal06RemainingAliases.leaf_node10,K811PhysicalLocal06RemainingAliases.leaf_node24,K811PhysicalLocal06RemainingAliases.leaf_node36,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode0,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode1,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode5,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode8,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode11,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode13,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode14,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode15,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode17,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode18,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode19,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode21,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode22,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode25,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode27,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode28,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode30,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode31,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode33,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode34,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode37,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode38,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode39,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode40,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode41,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode42,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode43,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode44,JonesRec.Holonomic.PhysicalSecondLocal06Data811.originalNode45]
  all_goals simp only [classResidual06,q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20]
  all_goals ring
#print axioms source_transport
variable [Algebra ℚ K]
theorem actual_source_zero (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) : classResidual06 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0 := by
  rw [← source_transport]
  exact JonesRec.Holonomic.PhysicalSecondLocal06Assembly811.literal_coefficient_at v hv n k2 k3 hk
#print axioms actual_source_zero
end
end JonesRec.Skein.K811PhysicalInteriorClass06
