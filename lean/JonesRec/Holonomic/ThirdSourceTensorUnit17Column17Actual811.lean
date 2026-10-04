import JonesRec.Holonomic.ThirdSourceTensorUnit17Column17Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Recipe811
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C17.ActualCoefficient
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column17Actual811
open ThirdSourceTensorUnit17Recipe811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
theorem linear17 (v N Z Y : K) : linearWeights v N Z 3=ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C17.ActualCoefficient.coefficient v N Z Y 0 := by rfl
#print axioms linear17
theorem zero1 (v N Z Y : K) : zeroWeights v N Z 0=ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C17.ActualCoefficient.coefficient v N Z Y 1 := by rfl
#print axioms zero1
theorem zero11 (v N Z Y : K) : zeroWeights v N Z 5=ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C17.ActualCoefficient.coefficient v N Z Y 2 := by rfl
#print axioms zero11
theorem zero17 (v N Z Y : K) : zeroWeights v N Z 8=ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C17.ActualCoefficient.coefficient v N Z Y 3 := by rfl
#print axioms zero17
theorem actual_combined_column17 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 17=0 := by
  rw [ThirdSourceTensorUnit17Column17Assembly811.combined_column17,
    linear17 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero11 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero17 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C17.ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_combined_column17
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column17Actual811
