import JonesRec.Holonomic.ThirdSourceTensorUnitWeight99Cancellation811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight99Structure811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight99Numerator811
import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
import JonesRec.Holonomic.ThirdSourceMoments811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight9Scalar811
open ThirdSourceTensorCanonicalBinding811 FirstK2CoefficientRecipes811 SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
def normalized99 (v N Y : K) : K :=
  (v^6*N^4*Y-v^4*N^4-v^4*N^2*Y^2-v^4*N^2*Y+2*v^2*N^2+v^2*Y^2+Y^2-2*Y)/(N^2*(v^2*Y-1)^2)

theorem actual_weight99 (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    weightedCoefficient10 1 v N Y*ThirdSourceIndex811.nodeFlat v N Z Y 1 1 -
    SecondSourceTwoPrimitive811.primitive 1 v N Y = normalized99 v N Y := by
  change (-numerator10 v N Y/(v^2*Y*N^2*reducedDenominator10 v N Y)) *
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) -
    (1/Y-1/(v^2*N^2)) = _
  have hp : (-numerator10 v N Y/(v^2*Y*N^2*reducedDenominator10 v N Y)) *
      ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) =
      -(ThirdSourceTensorUnitWeight99Numerator811.H v N Y)*(v^2*N^2-Y)/(v^2*N^2*Y*(v^2*Y-1)^2) := by
    rw [ThirdSourceTensorUnitWeight99Numerator811.factor]
    simpa only [reducedDenominator10,pow_zero,one_mul,mul_one,mul_assoc] using
      ThirdSourceTensorUnitWeight99Cancellation811.cancel_product v N Y
        (v^2*Y-1) (v^4*N^2*Y-1) (v^2-1)
        (ThirdSourceTensorUnitWeight99Numerator811.H v N Y) (v^2*N^2-Y)
        hOuter.v_ne hOuter.N_ne hY hMoment.self hMoment.mixed hOuter.quantum
  rw [hp]
  let L : K := Y+v^2*Y+v^2*N^2-v^4*N^2*Y-2
  have hH : ThirdSourceTensorUnitWeight99Numerator811.H v N Y+(v^2*Y-1)^2 = v^2*Y*L := by
    unfold ThirdSourceTensorUnitWeight99Numerator811.H L
    ring
  have hf := ThirdSourceTensorUnitWeight99Cancellation811.finish v N Y (v^2*Y-1)
      (ThirdSourceTensorUnitWeight99Numerator811.H v N Y) (v^2*N^2-Y) L
      hOuter.v_ne hOuter.N_ne hY hMoment.self hH rfl
  rw [hf]
  unfold normalized99 L
  congr 1
  ring

#print axioms actual_weight99
theorem actual_weight119 (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y*SecondSourceDirectVolume811.constantCoefficient v Y*ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 = (v^2*N^2-Y)/(N^2*(v^2*Y-1)) := by
  change (-Y*(v^2-1)^4/(v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1))) *
    (-v^3*(v^2*Y-1)/(v^2-1)^2) *
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) - 0 = _
  rw [sub_zero]
  exact ThirdSourceTensorUnitWeight99Cancellation811.cancel_direct v N Y
    (v^2*Y-1) (v^4*N^2*Y-1) (v^2-1) (v^2*N^2-Y)
    hOuter.v_ne hOuter.N_ne hY hMoment.self hMoment.mixed hOuter.quantum

#print axioms actual_weight99
#print axioms actual_weight119
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight9Scalar811
