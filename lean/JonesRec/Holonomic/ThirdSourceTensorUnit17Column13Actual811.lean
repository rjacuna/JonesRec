import JonesRec.Holonomic.ThirdSourceTensorUnit17Column13Assembly811
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C13.ActualCoefficient
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column13Actual811
open ThirdSourceTensorUnit17Recipe811 ThirdSourceTensorUnit17Column13Assembly811
open ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C13
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
theorem selected38 (v N Z Y : K) : selectedWeights v N Z 4 = ActualCoefficient.coefficient v N Z Y 0 := by rfl
theorem selected56 (v N Z Y : K) : selectedWeights v N Z 9 = ActualCoefficient.coefficient v N Z Y 1 := by rfl
theorem zero1 (v N Z Y : K) : zeroWeights v N Z 0 = ActualCoefficient.coefficient v N Z Y 2 := by rfl
theorem zero9 (v N Z Y : K) : zeroWeights v N Z 4 = ActualCoefficient.coefficient v N Z Y 3 := by rfl
theorem zero13 (v N Z Y : K) : zeroWeights v N Z 6 = ActualCoefficient.coefficient v N Z Y 4 := by rfl
theorem actual_combined_column13 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 13 = 0 := by
  rw [combined_column13]
  rw [selected38 v (v^n) ((v^k3)^2) ((v^k2)^2),
    selected56 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero9 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero13 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_combined_column13
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column13Actual811
