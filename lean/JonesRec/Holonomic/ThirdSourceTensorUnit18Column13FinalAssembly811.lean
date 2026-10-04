import JonesRec.Holonomic.ThirdSourceTensorUnit18Column13Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column13Assembly811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit18Column13FinalAssembly811
open ThirdSourceTensorUnit18Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column13Support811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem combined_column13 (v N Y Z : K) : combined v N Y Z 13 =
    selectedWeights v N Z 4*coreSelected v N Y 38 13 +
    selectedWeights v N Z 9*coreSelected v N Y 56 13 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 13 +
    zeroWeights v N Z 4*coreWeight 1 v N Y Z 9 13 +
    zeroWeights v N Z 6*coreWeight 1 v N Y Z 13 13 := by
  unfold combined
  simp_rw [linear_zero,mul_zero,Finset.sum_const_zero,add_zero]
  exact ThirdSourceTensorUnit17Column13Assembly811.combined_column13_aux v N Y Z _ _

#print axioms combined_column13
theorem actual_column13_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 13 = 0 := by
  rw [combined_column13,
    ThirdSourceTensorUnit18Column13Recipe811.selected38 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column13Recipe811.selected56 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column13Recipe811.zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column13Recipe811.zero9 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column13Recipe811.zero13 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C13.ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_column13_at
end
end JonesRec.Holonomic.ThirdSourceTensorUnit18Column13FinalAssembly811
