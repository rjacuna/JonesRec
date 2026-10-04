import JonesRec.Holonomic.ThirdSourceTensorUnit17Column15Assembly811
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C15.ActualCoefficient
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column15Actual811
open ThirdSourceTensorUnit17Recipe811 ThirdSourceTensorUnit17Column15Assembly811
open ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C15
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
theorem linear15 (v N Z Y : K) : linearWeights v N Z 2 = ActualCoefficient.coefficient v N Z Y 0 := by rfl
theorem zero1 (v N Z Y : K) : zeroWeights v N Z 0 = ActualCoefficient.coefficient v N Z Y 1 := by rfl
theorem zero9 (v N Z Y : K) : zeroWeights v N Z 4 = ActualCoefficient.coefficient v N Z Y 2 := by rfl
theorem zero11 (v N Z Y : K) : zeroWeights v N Z 5 = ActualCoefficient.coefficient v N Z Y 3 := by rfl
theorem zero13 (v N Z Y : K) : zeroWeights v N Z 6 = ActualCoefficient.coefficient v N Z Y 4 := by rfl
theorem zero15 (v N Z Y : K) : zeroWeights v N Z 7 = ActualCoefficient.coefficient v N Z Y 5 := by rfl
theorem actual_combined_column15 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 15 = 0 := by
  rw [combined_column15]
  rw [linear15 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero9 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero11 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero13 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero15 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_combined_column15
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column15Actual811
