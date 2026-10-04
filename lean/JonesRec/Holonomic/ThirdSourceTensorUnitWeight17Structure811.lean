import JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Structure811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight17Structure811
open ThirdSourceTensorCanonicalBinding811 SecondSourceTwoPrimitiveCanceled811 SecondSourceDirectVolume811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
theorem canonical117 (v N Y Z : K) : coreWeight 1 v N Y Z 1 17 =
    weightedCoefficient8 1 v N Y*ThirdSourceIndex811.nodeFlat v N Z Y 1 1-0 := by
  rfl
#print axioms canonical117
theorem canonical1117 (v N Y Z : K) : coreWeight 1 v N Y Z 11 17 =
    weightedIndex 1 v N Y*(topCoefficient v N Y*(v^2*N^2-1/(v^4*N^2)))*
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1-0 := by
  have hr : coreBits (11:Fin 22)=(5,1) := by decide
  have hc : coreBits (17:Fin 22)=(8,1) := by decide
  have hne : (17:Fin 22)≠11 := by decide
  simp only [coreWeight,coreProduct,hr,hc,if_neg hne]
  congr 2
#print axioms canonical1117
theorem canonical1717 (kind : Fin 2) (v N Y Z : K) : coreWeight kind v N Y Z 17 17 =
    weightedIndex kind v N Y*RankFourPrimitive811.topMultiplier v N Y*
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1-SecondSourceTwoPrimitive811.primitive kind v N Y := by
  have hr : coreBits (17:Fin 22)=(8,1) := by decide
  simp only [coreWeight,coreProduct,hr,if_pos rfl]
  congr 2
#print axioms canonical1717
theorem same_diagonal (kind : Fin 2) (v N Y Z : K) :
    coreWeight kind v N Y Z 17 17 = coreWeight kind v N Y Z 15 15 := by
  exact (canonical1717 kind v N Y Z).trans
    (ThirdSourceTensorUnitWeight15Structure811.canonical1515 kind v N Y Z).symm
#print axioms same_diagonal
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight17Structure811
