import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811

namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight13Structure811
open ThirdSourceTensorCanonicalBinding811 SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
set_option maxRecDepth 100000

/-- Isolate the scalar formula before doing any field arithmetic. -/
theorem canonical113 (v N Y Z : K) : coreWeight 1 v N Y Z 1 13 =
    weightedCoefficient6 1 v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 := by
  rfl
#print axioms canonical113

theorem canonical913 (v N Y Z : K) : coreWeight 1 v N Y Z 9 13 =
    weightedCoefficient11 1 v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 := by
  rfl
#print axioms canonical913

end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight13Structure811
