import JonesRec.Holonomic.ThirdSourceTensorUnit17Column21Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Recipe811
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C21.ActualCoefficient
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column21Actual811
open ThirdSourceTensorUnit17Recipe811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
theorem linear21 (v N Z Y : K) : linearWeights v N Z 5=ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C21.ActualCoefficient.coefficient v N Z Y 0 := by rfl
#print axioms linear21
theorem zero9 (v N Z Y : K) : zeroWeights v N Z 4=ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C21.ActualCoefficient.coefficient v N Z Y 1 := by rfl
#print axioms zero9
theorem zero21 (v N Z Y : K) : zeroWeights v N Z 10=ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C21.ActualCoefficient.coefficient v N Z Y 2 := by rfl
#print axioms zero21
theorem actual_combined_column21 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 21=0 := by
  rw [ThirdSourceTensorUnit17Column21Assembly811.combined_column21,
    linear21 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero9 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero21 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C21.ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_combined_column21
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column21Actual811
