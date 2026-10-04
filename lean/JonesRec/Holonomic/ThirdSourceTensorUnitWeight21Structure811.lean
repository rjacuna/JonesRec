import JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Structure811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight21Structure811
open ThirdSourceTensorCanonicalBinding811 SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
theorem canonical921 (v N Y Z : K) : coreWeight 1 v N Y Z 9 21 =
    (-weightedCoefficient14 1 v N Y*RankFourPrimitiveBinding811.literalBirth v N)*
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1-0 := by
  rfl
#print axioms canonical921
theorem canonical2121 (kind : Fin 2) (v N Y Z : K) : coreWeight kind v N Y Z 21 21 =
    weightedIndex kind v N Y*RankFourPrimitive811.topMultiplier v N Y*
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1-SecondSourceTwoPrimitive811.primitive kind v N Y := by
  have hr : coreBits (21:Fin 22)=(10,1) := by decide
  simp only [coreWeight,coreProduct,hr,if_pos rfl]
  congr 2
#print axioms canonical2121
theorem same_diagonal (kind : Fin 2) (v N Y Z : K) :
    coreWeight kind v N Y Z 21 21=coreWeight kind v N Y Z 15 15 := by
  exact (canonical2121 kind v N Y Z).trans
    (ThirdSourceTensorUnitWeight15Structure811.canonical1515 kind v N Y Z).symm
#print axioms same_diagonal
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight21Structure811
