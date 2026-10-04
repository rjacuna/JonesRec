import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight119Structure811
open ThirdSourceTensorCanonicalBinding811 SecondSourceDirectVolume811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
theorem canonical119 (v N Y Z : K) : coreWeight 1 v N Y Z 11 9 =
    SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y*constantCoefficient v Y*ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 := by
  have hr : coreBits (11:Fin 22)=(5,1) := by decide
  have hc : coreBits (9:Fin 22)=(4,1) := by decide
  have hne : (9:Fin 22)≠11 := by decide
  simp only [coreWeight,coreProduct,hr,hc,if_neg hne]
  congr 2
#print axioms canonical119
theorem canonical139 (v N Y Z : K) : coreWeight 1 v N Y Z 13 9 =
    SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y*constantCoefficient v Y*ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 := by
  have hr : coreBits (13:Fin 22)=(6,1) := by decide
  have hc : coreBits (9:Fin 22)=(4,1) := by decide
  have hne : (9:Fin 22)≠13 := by decide
  simp only [coreWeight,coreProduct,hr,hc,if_neg hne]
  congr 2
#print axioms canonical139
theorem same_weight139 (v N Y Z : K) :
    coreWeight 1 v N Y Z 13 9 = coreWeight 1 v N Y Z 11 9 := by
  exact (canonical139 v N Y Z).trans (canonical119 v N Y Z).symm
#print axioms same_weight139
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight119Structure811
