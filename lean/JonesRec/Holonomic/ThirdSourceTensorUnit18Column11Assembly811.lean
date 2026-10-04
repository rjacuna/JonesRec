import JonesRec.Holonomic.ThirdSourceTensorUnit18Column11Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column11Assembly811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit18Column11Assembly811
open ThirdSourceTensorUnit18Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column11Support811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem combined_column11 (v N Y Z : K) : combined v N Y Z 11 =
    selectedWeights v N Z 3*coreSelected v N Y 36 11 +
    selectedWeights v N Z 8*coreSelected v N Y 54 11 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 11 +
    zeroWeights v N Z 5*coreWeight 1 v N Y Z 11 11 := by
  unfold combined
  simp_rw [linear_zero,mul_zero,Finset.sum_const_zero,add_zero]
  exact ThirdSourceTensorUnit17Column11Assembly811.combined_column11_aux v N Y Z _ _

#print axioms combined_column11
theorem actual_column11_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 11 = 0 := by
  rw [combined_column11,
    ThirdSourceTensorUnit18Column11Recipe811.selected36 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column11Recipe811.selected54 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column11Recipe811.zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column11Recipe811.zero11 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C11.ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_column11_at
end
end JonesRec.Holonomic.ThirdSourceTensorUnit18Column11Assembly811
