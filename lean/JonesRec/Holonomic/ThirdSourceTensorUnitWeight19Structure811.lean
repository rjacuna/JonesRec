import JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Structure811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight19Structure811
open ThirdSourceTensorCanonicalBinding811 SecondSourceTwoPrimitiveCanceled811 SecondSourceDirectVolume811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
theorem canonical119 (v N Y Z : K) : coreWeight 1 v N Y Z 1 19 =
    weightedCoefficient9 1 v N Y*ThirdSourceIndex811.nodeFlat v N Z Y 1 1-0 := by
  change (weightedCoefficient9 1 v N Y-0*RankFourPrimitive811.gSelf v N)*_-0=_
  simp only [zero_mul,sub_zero]
  rfl
#print axioms canonical119
theorem canonical919 (v N Y Z : K) : coreWeight 1 v N Y Z 9 19 =
    (weightedCoefficient13 1 v N Y-weightedCoefficient14 1 v N Y*RankFourPrimitive811.gSelf v N)*
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1-0 := by
  rfl
#print axioms canonical919
theorem canonical1319 (v N Y Z : K) : coreWeight 1 v N Y Z 13 19 =
    weightedIndex 1 v N Y*(topCoefficient v N Y*(v^2*N^2-1/v^2))*
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1-0 := by
  have hr : coreBits (13:Fin 22)=(6,1) := by decide
  have hc : coreBits (19:Fin 22)=(9,1) := by decide
  have hne : (19:Fin 22)≠13 := by decide
  simp only [coreWeight,coreProduct,hr,hc,if_neg hne]
  congr 2
#print axioms canonical1319
theorem canonical1919 (kind : Fin 2) (v N Y Z : K) : coreWeight kind v N Y Z 19 19 =
    weightedIndex kind v N Y*RankFourPrimitive811.topMultiplier v N Y*
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1-SecondSourceTwoPrimitive811.primitive kind v N Y := by
  have hr : coreBits (19:Fin 22)=(9,1) := by decide
  simp only [coreWeight,coreProduct,hr,if_pos rfl]
  congr 2
#print axioms canonical1919
theorem same_diagonal (kind : Fin 2) (v N Y Z : K) :
    coreWeight kind v N Y Z 19 19=coreWeight kind v N Y Z 15 15 := by
  exact (canonical1919 kind v N Y Z).trans
    (ThirdSourceTensorUnitWeight15Structure811.canonical1515 kind v N Y Z).symm
#print axioms same_diagonal
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight19Structure811
