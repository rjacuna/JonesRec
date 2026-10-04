import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C0.SourceBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C0.ActualCoefficient
open Fractions SourceBindings ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def coefficient (v N Z Y : K) (i : Fin 4) : K := a v N Z Y i / b v N Z Y i

theorem actual_coefficient (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
  coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 0 * coreSelected v (v^n) ((v^k2)^2) 0 0 +
  coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 1 * coreSelected v (v^n) ((v^k2)^2) 5 0 +
  coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 2 * coreSelected v (v^n) ((v^k2)^2) 27 0 +
  coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 3 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 2 0 =
  0 := by
  have ho : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k3)^2) := by
    simpa using ThirdSourceIndex811.regular_at v n 0 k3 hk
  have hm := ThirdSourceMoments811.regular_at v n k2
  have hy : (v^k2)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero)
  have h := fraction_identity v n k2 k3 hk
  rw [Fin.sum_univ_four] at h
  rw [← selected0,← selected5,← selected27,← weight20 _ _ _ _ ho hm hy] at h
  simpa only [coefficient] using h
#print axioms actual_coefficient
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C0.ActualCoefficient
