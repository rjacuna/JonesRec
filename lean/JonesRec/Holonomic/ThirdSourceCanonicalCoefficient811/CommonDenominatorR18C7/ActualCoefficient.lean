import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C7.SourceBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C7.ActualCoefficient
open Fractions ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def coefficient (v N Z Y : K) (i : Fin 4) : K := a v N Z Y i / b v N Z Y i

theorem actual_coefficient (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 0 * coreWeight 0 v (v^n) ((v^k2)^2) ((v^k3)^2) 7 7 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 1 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 1 7 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 2 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 3 7 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 3 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 7 7 = 0 := by
  have h := fraction_identity v n k2 k3 hk
  have ho : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k3)^2) := by
    simpa using ThirdSourceIndex811.regular_at v n 0 k3 hk
  have hm := ThirdSourceMoments811.regular_at v n k2
  have hY := pow_ne_zero 2 (pow_ne_zero k2 (Ore.QGeneric.ne_zero (q:=v)))
  norm_num only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ] at h
  erw [SourceBindings.fraction_weight077 _ _ _ _ ho hm hY,
    SourceBindings.fraction_weight17 _ _ _ _ ho hm hY,
    SourceBindings.fraction_weight37 _ _ _ _ ho hm hY,
    SourceBindings.fraction_weight177 _ _ _ _ ho hm hY] at h
  unfold coefficient
  linear_combination (norm := ring_nf!) h
#print axioms actual_coefficient
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C7.ActualCoefficient
