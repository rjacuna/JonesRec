import JonesRec.Holonomic.ThirdSourceTensorUnit17Column11Assembly811
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C11.ActualCoefficient
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column11Actual811
open ThirdSourceTensorUnit17Recipe811 ThirdSourceTensorUnit17Column11Assembly811
open ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C11
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem selected36 (v N Z Y : K) : selectedWeights v N Z 3 = ActualCoefficient.coefficient v N Z Y 0 := by
  rfl
theorem selected54 (v N Z Y : K) : selectedWeights v N Z 8 = ActualCoefficient.coefficient v N Z Y 1 := by
  rfl
theorem zero1 (v N Z Y : K) : zeroWeights v N Z 0 = ActualCoefficient.coefficient v N Z Y 2 := by
  rfl
theorem zero11 (v N Z Y : K) : zeroWeights v N Z 5 = ActualCoefficient.coefficient v N Z Y 3 := by
  rfl
theorem actual_combined_column11 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 11 = 0 := by
  rw [combined_column11]
  rw [selected36 v (v^n) ((v^k3)^2) ((v^k2)^2),
    selected54 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero11 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_combined_column11
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column11Actual811
