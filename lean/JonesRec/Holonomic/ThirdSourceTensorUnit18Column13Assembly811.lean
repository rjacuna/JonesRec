import JonesRec.Holonomic.ThirdSourceTensorUnit18Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column1Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column3Assembly811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit18Column13Assembly811
open ThirdSourceTensorUnit18Recipe811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem combined_column1 (v N Y Z : K) : combined v N Y Z 1 =
    selectedWeights v N Z 0*coreSelected v N Y 28 1 +
    selectedWeights v N Z 5*coreSelected v N Y 44 1 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 1 +
    zeroWeights v N Z 1*coreWeight 1 v N Y Z 3 1 := by
  unfold combined
  simp_rw [ThirdSourceTensorUnit17Column1Assembly811.linear_zero1,mul_zero,Finset.sum_const_zero,add_zero]
  exact ThirdSourceTensorUnit17Column1Assembly811.combined_column1_aux v N Y Z _ _

theorem actual_combined_column1 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 1 =
      0 := by
  rw [combined_column1]
  rw [column1_selected28 v (v^n) ((v^k3)^2) ((v^k2)^2),
    column1_selected44 v (v^n) ((v^k3)^2) ((v^k2)^2),
    column1_zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    column1_zero3 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C1.ActualCoefficient.actual_coefficient v n k2 k3 hk

theorem combined_column3 (v N Y Z : K) : combined v N Y Z 3 =
    selectedWeights v N Z 1*coreSelected v N Y 30 3 +
    selectedWeights v N Z 6*coreSelected v N Y 46 3 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 3 +
    zeroWeights v N Z 1*coreWeight 1 v N Y Z 3 3 := by
  unfold combined
  simp_rw [ThirdSourceTensorUnit17Column3Assembly811.linear_zero3,mul_zero,Finset.sum_const_zero,add_zero]
  exact ThirdSourceTensorUnit17Column3Assembly811.combined_column3_aux v N Y Z _ _

theorem actual_combined_column3 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 3 =
      ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2) := by
  rw [combined_column3]
  rw [column3_selected30 v (v^n) ((v^k3)^2) ((v^k2)^2),
    column3_selected46 v (v^n) ((v^k3)^2) ((v^k2)^2),
    column3_zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    column3_zero3 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.ActualCoefficient.actual_coefficient v n k2 k3 hk

#print axioms actual_combined_column1
#print axioms actual_combined_column3
end
end JonesRec.Holonomic.ThirdSourceTensorUnit18Column13Assembly811
