import JonesRec.Holonomic.ThirdSourceTensorUnit18Recipe811
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C7.ActualCoefficient
namespace JonesRec.Holonomic.ThirdSourceTensorUnit18Column7Recipe811
open ThirdSourceTensorUnit18Recipe811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxRecDepth 100000
theorem linear7 (v N Z Y : K) : linearWeights v N Z 1 = ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C7.ActualCoefficient.coefficient v N Z Y 0 := by
  rfl
#print axioms linear7
theorem zero1 (v N Z Y : K) : zeroWeights v N Z 0 = ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C7.ActualCoefficient.coefficient v N Z Y 1 := by
  rfl
#print axioms zero1
theorem zero3 (v N Z Y : K) : zeroWeights v N Z 1 = ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C7.ActualCoefficient.coefficient v N Z Y 2 := by
  rfl
#print axioms zero3
theorem zero7 (v N Z Y : K) : zeroWeights v N Z 3 = ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C7.ActualCoefficient.coefficient v N Z Y 3 := by
  rfl
#print axioms zero7
end
end JonesRec.Holonomic.ThirdSourceTensorUnit18Column7Recipe811
