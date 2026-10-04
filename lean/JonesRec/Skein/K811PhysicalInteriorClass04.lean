import JonesRec.Skein.K811PhysicalInteriorModel
import JonesRec.Holonomic.PhysicalSecondLocal04Assembly811
import JonesRec.Skein.K811PhysicalLocal04RemainingAliases
namespace JonesRec.Skein.K811PhysicalInteriorClass04
open K811PhysicalInteriorModel
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem source_transport (v N Y Z : K) : (∑ i : Fin 3, JonesRec.Holonomic.PhysicalSecondLocal04Data811.originalSignedTerms v N Y Z i) = classResidual04 v N Y Z := by
  simp only [JonesRec.Holonomic.PhysicalSecondLocal04Data811.originalSignedTerms,Fin.sum_univ_succ,Matrix.cons_val_succ,Matrix.cons_val_zero]
  all_goals simp only [K811PhysicalLocal04RemainingAliases.leaf_node2,K811PhysicalLocal04RemainingAliases.leaf_node3,K811PhysicalLocal04RemainingAliases.leaf_node4,K811PhysicalLocal04RemainingAliases.leaf_node6,K811PhysicalLocal04RemainingAliases.leaf_node7,JonesRec.Holonomic.PhysicalSecondLocal04Data811.originalNode0,JonesRec.Holonomic.PhysicalSecondLocal04Data811.originalNode1,JonesRec.Holonomic.PhysicalSecondLocal04Data811.originalNode5,JonesRec.Holonomic.PhysicalSecondLocal04Data811.originalNode8]
  all_goals simp only [classResidual04,q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20]
  all_goals ring
#print axioms source_transport
variable [Algebra ℚ K]
theorem actual_source_zero (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) : classResidual04 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0 := by
  rw [← source_transport]
  exact JonesRec.Holonomic.PhysicalSecondLocal04Assembly811.literal_coefficient_at v hv n k2 k3 hk
#print axioms actual_source_zero
end
end JonesRec.Skein.K811PhysicalInteriorClass04
