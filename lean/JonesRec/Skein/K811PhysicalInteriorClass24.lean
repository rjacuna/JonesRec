import JonesRec.Skein.K811PhysicalInteriorModel
import JonesRec.Skein.K811PhysicalSecondLocal24Assembly811
namespace JonesRec.Skein.K811PhysicalInteriorClass24
open K811PhysicalInteriorModel
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem source_transport (v N Y Z : K) : (∑ i : Fin 1, JonesRec.Skein.K811PhysicalSecondLocal24Data811.originalSignedTerms v N Y Z i) = classResidual24 v N Y Z := by
  simp only [JonesRec.Skein.K811PhysicalSecondLocal24Data811.originalSignedTerms,Fin.sum_univ_succ,Matrix.cons_val_succ,Matrix.cons_val_zero]
  all_goals simp only [JonesRec.Skein.K811PhysicalSecondLocal24Data811.originalNode0,JonesRec.Skein.K811PhysicalSecondLocal24Data811.originalNode1]
  all_goals simp only [classResidual24,q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20]
  all_goals ring
#print axioms source_transport
variable [Algebra ℚ K]
theorem actual_source_zero (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) : classResidual24 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0 := by
  rw [← source_transport]
  exact JonesRec.Skein.K811PhysicalSecondLocal24Assembly811.literal_coefficient_at v hv n k2 k3 hk
#print axioms actual_source_zero
end
end JonesRec.Skein.K811PhysicalInteriorClass24
