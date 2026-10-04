import JonesRec.Holonomic.ThirdSourceTensorResidue1Column7Bindings811
import JonesRec.Holonomic.ThirdSourceTensorResidue1MiddleSupport811
namespace JonesRec.Holonomic.ThirdSourceTensorResidue1Column7Assembly811
open ThirdSourceTensorResidue1Recipe811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem combined_aux (v N Y Z : K) (a : Fin 20→K) (b : Fin 4→K) (c : Fin 3→K) :
    (∑ i, a i*coreSelected v N Y (selectedRows i) 7) +
    (∑ i, b i*coreWeight 0 v N Y Z (linearRows i) 7) +
    (∑ i, c i*coreWeight 1 v N Y Z (zeroRows i) 7) =
    a 9*coreSelected v N Y 12 7+a 19*coreSelected v N Y 50 7+
    b 2*coreWeight 0 v N Y Z 6 7+b 3*coreWeight 0 v N Y Z 7 7+
    c 0*coreWeight 1 v N Y Z 2 7+c 2*coreWeight 1 v N Y Z 7 7 := by
  simp_rw [ThirdSourceTensorResidue1MiddleSupport811.selected7 v N Y Z,
    ThirdSourceTensorResidue1MiddleSupport811.linear7 v N Y Z,
    ThirdSourceTensorResidue1MiddleSupport811.zero7 v N Y Z,mul_ite,mul_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.succ,Fin.ext_iff,add_assoc]
  rfl

theorem actual_combined (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v)
    (n k2 k3 : ℕ) (hk : k3<n) : combined v (v^n) ((v^k2)^2) ((v^k3)^2) 7=0 := by
  unfold combined
  rw [combined_aux,ThirdSourceTensorResidue1Column7Bindings811.selected12,
    ThirdSourceTensorResidue1Column7Bindings811.selected50,
    ThirdSourceTensorResidue1Column7Bindings811.linear6,
    ThirdSourceTensorResidue1Column7Bindings811.linear7,
    ThirdSourceTensorResidue1Column7Bindings811.zero2,
    ThirdSourceTensorResidue1Column7Bindings811.zero7]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C7.ActualCoefficient.actual_coefficient v hv n k2 k3 hk
#print axioms combined_aux
#print axioms actual_combined
end
end JonesRec.Holonomic.ThirdSourceTensorResidue1Column7Assembly811
