import JonesRec.Holonomic.ThirdSourceTensorUnit18Column9Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column9Assembly811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit18Column9Assembly811
open ThirdSourceTensorUnit18Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column9Support811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem combined_column9 (v N Y Z : K) : combined v N Y Z 9 =
    selectedWeights v N Z 2*coreSelected v N Y 34 9 +
    selectedWeights v N Z 7*coreSelected v N Y 52 9 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 9 +
    zeroWeights v N Z 4*coreWeight 1 v N Y Z 9 9 +
    zeroWeights v N Z 5*coreWeight 1 v N Y Z 11 9 +
    zeroWeights v N Z 6*coreWeight 1 v N Y Z 13 9 := by
  unfold combined
  simp_rw [linear_zero,mul_zero,Finset.sum_const_zero,add_zero]
  exact ThirdSourceTensorUnit17Column9Assembly811.combined_column9_aux v N Y Z _ _
theorem actual_column9_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 9 = 0 := by
  rw [combined_column9,
    ThirdSourceTensorUnit18Column9Recipe811.selected34 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column9Recipe811.selected52 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column9Recipe811.zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column9Recipe811.zero9 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column9Recipe811.zero11 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column9Recipe811.zero13 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C9.ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_column9_at
end
end JonesRec.Holonomic.ThirdSourceTensorUnit18Column9Assembly811
