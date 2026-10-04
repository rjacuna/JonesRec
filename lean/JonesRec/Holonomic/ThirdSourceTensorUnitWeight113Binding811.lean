import JonesRec.Holonomic.ThirdSourceTensorUnitWeight13Structure811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight13Scalar811

namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight113Binding811
open FirstK2CoefficientRecipes811 SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]

/-- The extra color factor is exactly the only difference between these rows. -/
theorem coefficient_ratio (v N Y : K) : weightedCoefficient6 1 v N Y =
    weightedCoefficient11 1 v N Y / (v^6*N^4-1) := by
  change -numerator6 v N Y / (v^2*Y*N^2*reducedDenominator6 v N Y) =
    (-numerator11 v N Y / (v^2*Y*N^2*reducedDenominator11 v N Y)) / _
  rw [← ThirdSourceTensorUnitWeight13Numerator811.same, div_div]
  congr 1
  unfold reducedDenominator6 reducedDenominator11
  ring

theorem actual_weight113 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 1 13 =
      (v^6*N^4*Y-v^6*N^4-v^4*N^2*Y^2+v^4*N^2*Y-v^2*N^2*Y+v^2*N^2+Y^2-Y) /
        (v^2*N^2*(v^2*Y-1)^2*(v^6*N^4-1)) := by
  calc
    _ = weightedCoefficient6 1 v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 :=
      ThirdSourceTensorUnitWeight13Structure811.canonical113 v N Y Z
    _ = (weightedCoefficient11 1 v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0) /
        (v^6*N^4-1) := by rw [coefficient_ratio]; simp only [sub_zero]; ring
    _ = _ := by rw [ThirdSourceTensorUnitWeight13Scalar811.scalar913 v N Y Z hOuter hMoment hY, div_div]

end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight113Binding811
#print axioms JonesRec.Holonomic.ThirdSourceTensorUnitWeight113Binding811.actual_weight113
