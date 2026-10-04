import JonesRec.Skein.K811PhysicalSecondLocal22Assembly811
import JonesRec.Holonomic.PhysicalSecondQuotientContraction811
namespace JonesRec.Holonomic.PhysicalSecondClass22QuotientBinding811
open JonesRec.Skein.K811PhysicalSecondLocal22Data811 PhysicalSecondQuotientRow811 ThirdSourceMoments811
variable {K : Type*} [Field K]
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
theorem quotient3_alias (v N Y Z : K) :
    originalNode3 v N Y Z = value2 v N Z := by
  unfold originalNode3 p5 p6 value2 numerator2 denominator2
  congr 1 <;> ring

theorem quotient6_alias (v N Y Z : K) :
    originalNode6 v N Y Z = value5 v N Z := by
  unfold originalNode6 p15 p16 value5 numerator5 denominator5
  congr 1 <;> ring

theorem quotient9_alias (v N Y Z : K) :
    originalNode9 v N Y Z = value12 v N Z := by
  unfold originalNode9 p25 p26 value12 numerator12 denominator12
  congr 1 <;> ring

theorem column_twenty_two (v N Y Z : K) :
    (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 22 =
      value2 v N Z * selectedMatrix130 v N Y 32 22 +
      value5 v N Z * selectedMatrix130 v N Y 72 22 +
      value12 v N Z * selectedMatrix130 v N Y 108 22 := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [row, selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp [add_assoc]

theorem shape4_alias (v N Y Z : K) :
    originalNode4 v N Y Z = selectedMatrix130 v N Y 32 22 := by
  simp [selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat, literalShape,
    literalNumerator, literalDenominator, originalNode4, p8, p9]
  <;> congr 1 <;> ring

theorem shape7_alias (v N Y Z : K) :
    originalNode7 v N Y Z = selectedMatrix130 v N Y 72 22 := by
  simp [selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat, literalShape,
    literalNumerator, literalDenominator, originalNode7, p18, p19]
  <;> congr 1 <;> ring

theorem shape10_alias (v N Y Z : K) :
    originalNode10 v N Y Z = selectedMatrix130 v N Y 108 22 := by
  simp [selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat, literalShape,
    literalNumerator, literalDenominator, originalNode10, p28, p29]
  <;> congr 1 <;> ring

theorem actual_quotient_terms (v N Y Z : K) :
    PhysicalSecondScalarAssembly811.momentRow v N Y (row v N Z) 22 =
      originalNode5 v N Y Z + originalNode8 v N Y Z + originalNode11 v N Y Z := by
  unfold PhysicalSecondScalarAssembly811.momentRow
  rw [column_twenty_two]
  simp only [originalNode5, originalNode8, originalNode11,
    quotient3_alias, quotient6_alias, quotient9_alias,
    shape4_alias, shape7_alias, shape10_alias]

#print axioms actual_quotient_terms
end JonesRec.Holonomic.PhysicalSecondClass22QuotientBinding811
