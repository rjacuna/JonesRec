import JonesRec.Holonomic.ThirdSourceTensorUnit17Column19Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Recipe811
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C19.ActualCoefficient
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column19Actual811
open ThirdSourceTensorUnit17Recipe811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
theorem linear19 (v N Z Y : K) : linearWeights v N Z 4=ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C19.ActualCoefficient.coefficient v N Z Y 0 := by rfl
#print axioms linear19
theorem zero1 (v N Z Y : K) : zeroWeights v N Z 0=ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C19.ActualCoefficient.coefficient v N Z Y 1 := by rfl
#print axioms zero1
theorem zero9 (v N Z Y : K) : zeroWeights v N Z 4=ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C19.ActualCoefficient.coefficient v N Z Y 2 := by rfl
#print axioms zero9
theorem zero13 (v N Z Y : K) : zeroWeights v N Z 6=ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C19.ActualCoefficient.coefficient v N Z Y 3 := by rfl
#print axioms zero13
theorem zero19 (v N Z Y : K) : zeroWeights v N Z 9=ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C19.ActualCoefficient.coefficient v N Z Y 4 := by rfl
#print axioms zero19
theorem actual_combined_column19 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 19=0 := by
  rw [ThirdSourceTensorUnit17Column19Assembly811.combined_column19,
    linear19 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero9 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero13 v (v^n) ((v^k3)^2) ((v^k2)^2),
    zero19 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C19.ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_combined_column19
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column19Actual811
