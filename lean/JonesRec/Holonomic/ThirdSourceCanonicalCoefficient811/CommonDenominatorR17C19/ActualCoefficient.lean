import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C19.SourceBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C19.ActualCoefficient
open Fractions ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
def coefficient (v N Z Y : K) (i : Fin 5) : K := a v N Z Y i/b v N Z Y i
theorem actual_coefficient (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 0*coreWeight 0 v (v^n) ((v^k2)^2) ((v^k3)^2) 19 19 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 1*coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 1 19 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 2*coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 9 19 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 3*coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 13 19 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 4*coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 19 19=0 := by
  have h := fraction_identity v n k2 k3 hk
  have ho : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k3)^2) := by
    simpa using ThirdSourceIndex811.regular_at v n 0 k3 hk
  have hm := ThirdSourceMoments811.regular_at v n k2
  have hY := pow_ne_zero 2 (pow_ne_zero k2 (Ore.QGeneric.ne_zero (q:=v)))
  rw [Fin.sum_univ_five] at h
  have hc1 : (v^2*(v^n)^2-1 : K)≠0 := by
    simpa only [pow_add,pow_mul] using QSeries.RacahNewton.power_minus_ne v (2+n*2) (by omega)
  have hc2 : (v^4*(v^n)^2-1 : K)≠0 := by
    simpa only [pow_add,pow_mul] using QSeries.RacahNewton.power_minus_ne v (4+n*2) (by omega)
  erw [SourceBindings.fraction_linear19 _ _ _ _ ho hm hY,
    SourceBindings.fraction_weight119 _ _ _ _ ho hm hY,
    SourceBindings.fraction_weight919 _ _ _ _ ho hm hY hc1 hc2,
    SourceBindings.fraction_weight1319 _ _ _ _ ho hm hY,
    SourceBindings.fraction_weight1919 _ _ _ _ ho hm hY] at h
  simpa only [coefficient,add_zero,add_assoc] using h
#print axioms actual_coefficient
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C19.ActualCoefficient
