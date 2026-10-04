import JonesRec.Holonomic.ThirdSourceTensorUnit17Column5Assembly811
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C5.ActualCoefficient
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column5Actual811
open ThirdSourceTensorUnit17Recipe811 ThirdSourceTensorUnit17Column5Assembly811
open ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C5
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem linear5 (v N Z Y : K) : linearWeights v N Z 0 = ActualCoefficient.coefficient v N Z Y 0 := by
  rfl
theorem zero1 (v N Z Y : K) : zeroWeights v N Z 0 = ActualCoefficient.coefficient v N Z Y 1 := by
  rfl
theorem zero3 (v N Z Y : K) : zeroWeights v N Z 1 = ActualCoefficient.coefficient v N Z Y 2 := by
  rfl
theorem zero5 (v N Z Y : K) : zeroWeights v N Z 2 = ActualCoefficient.coefficient v N Z Y 3 := by
  rfl
variable [Algebra ℚ K]
theorem actual_combined_column5 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 5 = 0 := by
  rw [combined_column5]
  rw [linear5 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero3 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero5 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_combined_column5
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column5Actual811
