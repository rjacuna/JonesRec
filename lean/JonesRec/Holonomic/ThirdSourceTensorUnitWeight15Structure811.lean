import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Structure811
open ThirdSourceTensorCanonicalBinding811 SecondSourceTwoPrimitiveCanceled811 SecondSourceDirectVolume811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
theorem canonical115 (v N Y Z : K) : coreWeight 1 v N Y Z 1 15 =
    weightedCoefficient7 1 v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 := by
  change (weightedCoefficient7 1 v N Y - 0*RankFourPrimitive811.gConst v N) * _ - 0 = _
  simp only [zero_mul,sub_zero]
  rfl
#print axioms canonical115
theorem canonical915 (v N Y Z : K) : coreWeight 1 v N Y Z 9 15 =
    (weightedCoefficient12 1 v N Y - weightedCoefficient14 1 v N Y*RankFourPrimitive811.gConst v N) * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 := by
  rfl
#print axioms canonical915
theorem canonical1115 (kind : Fin 2) (v N Y Z : K) : coreWeight kind v N Y Z 11 15 =
    weightedIndex kind v N Y * (-topCoefficient v N Y) * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 := by
  have hr : coreBits (11:Fin 22)=(5,1) := by decide
  have hc : coreBits (15:Fin 22)=(7,1) := by decide
  have hne : (15:Fin 22)≠11 := by decide
  simp only [coreWeight,coreProduct,hr,hc,if_neg hne]
  congr 2
#print axioms canonical1115
theorem canonical1315 (kind : Fin 2) (v N Y Z : K) : coreWeight kind v N Y Z 13 15 =
    weightedIndex kind v N Y * (-topCoefficient v N Y) * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 := by
  have hr : coreBits (13:Fin 22)=(6,1) := by decide
  have hc : coreBits (15:Fin 22)=(7,1) := by decide
  have hne : (15:Fin 22)≠13 := by decide
  simp only [coreWeight,coreProduct,hr,hc,if_neg hne]
  congr 2
#print axioms canonical1315
theorem canonical1515 (kind : Fin 2) (v N Y Z : K) : coreWeight kind v N Y Z 15 15 =
    weightedIndex kind v N Y * (RankFourPrimitive811.topMultiplier v N Y) * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - SecondSourceTwoPrimitive811.primitive kind v N Y := by
  have hr : coreBits (15:Fin 22)=(7,1) := by decide
  have hc : coreBits (15:Fin 22)=(7,1) := by decide
  simp only [coreWeight,coreProduct,hr,hc,if_pos rfl]
  congr 2
#print axioms canonical1515
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Structure811
