import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight99Structure811
open ThirdSourceTensorCanonicalBinding811 SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
/-- Shallow canonical binding; numerator10 stays opaque. -/
theorem canonical99 (v N Y Z : K) : coreWeight 1 v N Y Z 9 9 =
    weightedCoefficient10 1 v N Y*ThirdSourceIndex811.nodeFlat v N Z Y 1 1 -
    SecondSourceTwoPrimitive811.primitive 1 v N Y := by
  rfl
#print axioms canonical99
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight99Structure811
