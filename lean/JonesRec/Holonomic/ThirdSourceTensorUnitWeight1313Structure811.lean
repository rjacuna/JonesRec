import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight1313Structure811
open ThirdSourceTensorCanonicalBinding811 SecondSourceDirectVolume811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
theorem canonical1313 (v N Y Z : K) : coreWeight 1 v N Y Z 13 13 =
    SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y * selfCoefficient v Y *
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - SecondSourceTwoPrimitive811.primitive 1 v N Y := by
  have hr : coreBits (13:Fin 22)=(6,1) := by decide
  simp only [coreWeight,coreProduct,hr,if_pos rfl]
  congr 2
#print axioms canonical1313
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight1313Structure811
