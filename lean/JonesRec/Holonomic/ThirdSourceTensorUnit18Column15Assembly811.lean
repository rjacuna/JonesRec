import JonesRec.Holonomic.ThirdSourceTensorUnit18Column15Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column15Assembly811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit18Column15Assembly811
open ThirdSourceTensorUnit18Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column15Support811 ThirdSourceTensorCanonicalBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem combined_column15 (v N Y Z : K) : combined v N Y Z 15 =
    linearWeights v N Z 2*coreWeight 0 v N Y Z 15 15 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 15 +
    zeroWeights v N Z 4*coreWeight 1 v N Y Z 9 15 +
    zeroWeights v N Z 5*coreWeight 1 v N Y Z 11 15 +
    zeroWeights v N Z 6*coreWeight 1 v N Y Z 13 15 +
    zeroWeights v N Z 7*coreWeight 1 v N Y Z 15 15 := by
  unfold combined
  simp_rw [selected_zero,mul_zero,Finset.sum_const_zero,zero_add]
  exact ThirdSourceTensorUnit17Column15Assembly811.combined_column15_aux v N Y Z _ _
#print axioms combined_column15
theorem actual_column15_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 15 = 0 := by
  rw [combined_column15,
    ThirdSourceTensorUnit18Column15Recipe811.linear15 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column15Recipe811.zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column15Recipe811.zero9 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column15Recipe811.zero11 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column15Recipe811.zero13 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column15Recipe811.zero15 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C15.ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_column15_at
end
end JonesRec.Holonomic.ThirdSourceTensorUnit18Column15Assembly811
