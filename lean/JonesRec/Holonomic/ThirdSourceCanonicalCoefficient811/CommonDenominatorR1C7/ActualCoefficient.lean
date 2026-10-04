import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C7.SourceBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C7.ActualCoefficient
open Fractions SourceBindings ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
def coefficient (v N Z Y : K) (i : Fin 6) : K := a v N Z Y i/b v N Z Y i

theorem actual_coefficient (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v)
    (n k2 k3 : ℕ) (hk : k3<n) :
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 0 * coreSelected v (v^n) ((v^k2)^2) 12 7 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 1 * coreSelected v (v^n) ((v^k2)^2) 50 7 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 2 * coreWeight 0 v (v^n) ((v^k2)^2) ((v^k3)^2) 6 7 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 3 * coreWeight 0 v (v^n) ((v^k2)^2) ((v^k3)^2) 7 7 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 4 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 2 7 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 5 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 7 7 = 0 := by
  have ho : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k3)^2) := by
    simpa using ThirdSourceIndex811.regular_at v n 0 k3 hk
  have hm := ThirdSourceMoments811.regular_at v n k2
  have hy : (v^k2)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero)
  have h := fraction_identity v hv n k2 k3 hk
  rw [Fin.sum_univ_six] at h
  rw [← selected12,← selected50,← weight0_67 _ _ _ _ ho hm hy,
    ← weight0_77 _ _ _ _ ho hm hy,← weight1_27 _ _ _ _ ho hm hy,
    ← weight1_77 _ _ _ _ ho hm hy] at h
  simpa only [coefficient] using h
#print axioms actual_coefficient
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C7.ActualCoefficient
