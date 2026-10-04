import JonesRec.Holonomic.ThirdSourceTensorUnitWeight13Numerator811
import JonesRec.Holonomic.SecondSourceTwoPrimitiveCanceled811
import JonesRec.Holonomic.ThirdSourceMoments811
import Mathlib.Tactic.FieldSimp

namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight13Scalar811
open FirstK2CoefficientRecipes811 SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000

theorem cancel_product (v N Y s m u a b t : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hY : Y ≠ 0)
    (hs : s ≠ 0) (hm : m ≠ 0) (hu : u ≠ 0) :
    (-(v*N^2*Y^2*a*u^2*b)/(v^2*Y*N^2*(-1*s^2*m))) *
      (t*m/(N^2*Y*v*u^2)) = a*b*t/(v^2*N^2*s^2) := by
  field_simp [hv,hN,hY,hs,hm,hu] <;> ring

theorem scalar913 (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    weightedCoefficient11 1 v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 =
    (v^6*N^4*Y-v^6*N^4-v^4*N^2*Y^2+v^4*N^2*Y-v^2*N^2*Y+v^2*N^2+Y^2-Y) /
      (v^2*N^2*(v^2*Y-1)^2) := by
  change (-numerator11 v N Y/(v^2*Y*N^2*reducedDenominator11 v N Y)) *
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) - 0 = _
  rw [sub_zero, ← ThirdSourceTensorUnitWeight13Numerator811.same,
    ThirdSourceTensorUnitWeight13Numerator811.factor]
  have hc := cancel_product v N Y (v^2*Y-1) (v^4*N^2*Y-1) (v^2-1)
    (1-Y) (1-v^4*N^2) (v^2*N^2-Y)
    hOuter.v_ne hOuter.N_ne hY hMoment.self hMoment.mixed hOuter.quantum
  simp only [reducedDenominator11,pow_zero,mul_one,mul_assoc] at ⊢ hc
  rw [hc]
  congr 1
  ring

end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight13Scalar811
#print axioms JonesRec.Holonomic.ThirdSourceTensorUnitWeight13Scalar811.scalar913
