import JonesRec.Skein.K811PhysicalInteriorModel
import JonesRec.Skein.K811PhysicalLocal00RemainingAliases
import JonesRec.Holonomic.PhysicalSecondLocal00Assembly811
namespace JonesRec.Skein.K811PhysicalInteriorClass00
open K811PhysicalInteriorModel K811PhysicalLocal00RemainingAliases
open Holonomic.PhysicalSecondLocal00Data811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem source_transport (v N Y Z : K) : originalNodes v N Y Z 5+originalNodes v N Y Z 8-originalNodes v N Y Z 2 = classResidual00 v N Y Z := by
  have h2 := leaf_node2 v N Y Z
  have h3 := leaf_node3 v N Y Z
  have h4 := leaf_node4 v N Y Z
  have h6 := leaf_node6 v N Y Z
  have h7 := leaf_node7 v N Y Z
  change p2 v N Y Z/p3 v N Y Z = _ at h2
  change p5 v N Y Z/p6 v N Y Z = _ at h3
  change p1 v N Y Z/p1 v N Y Z = _ at h4
  change p8 v N Y Z/p9 v N Y Z = _ at h6
  change p11 v N Y Z/p12 v N Y Z = _ at h7
  change (p5 v N Y Z/p6 v N Y Z)*(p1 v N Y Z/p1 v N Y Z)+(p8 v N Y Z/p9 v N Y Z)*(p11 v N Y Z/p12 v N Y Z)-p2 v N Y Z/p3 v N Y Z = _
  rw [h2,h3,h4,h6,h7]
  simp only [classResidual00,q0,q1]
  ring
#print axioms source_transport
variable [Algebra ℚ K]
theorem actual_source_zero (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) : classResidual00 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0 := by
  rw [← source_transport]
  change (p5 _ _ _ _/p6 _ _ _ _)*(p1 _ _ _ _/p1 _ _ _ _)+(p8 _ _ _ _/p9 _ _ _ _)*(p11 _ _ _ _/p12 _ _ _ _)-p2 _ _ _ _/p3 _ _ _ _ = 0
  have h := Holonomic.PhysicalSecondLocal00Assembly811.literal_coefficient_at v n k2 k3
  linear_combination -h
#print axioms actual_source_zero
end
end JonesRec.Skein.K811PhysicalInteriorClass00
