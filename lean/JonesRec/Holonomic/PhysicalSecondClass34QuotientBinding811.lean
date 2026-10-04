import JonesRec.Skein.K811PhysicalSecondLocal34Assembly811
import JonesRec.Holonomic.PhysicalSecondQuotientContraction811
namespace JonesRec.Holonomic.PhysicalSecondClass34QuotientBinding811
open JonesRec.Skein.K811PhysicalSecondLocal34Data811 PhysicalSecondQuotientRow811 ThirdSourceMoments811
variable {K : Type*} [Field K]
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
theorem quotient3_alias (v N Y Z : K) :
    originalNode3 v N Y Z = value2 v N Z := by
  unfold originalNode3 p5 p6 value2 numerator2 denominator2
  congr 1 <;> ring

theorem quotient6_alias (v N Y Z : K) :
    originalNode6 v N Y Z = value16 v N Z := by
  unfold originalNode6 p15 p16 value16 numerator16 denominator16
  congr 1 <;> ring

theorem shape4_alias (v N Y Z : K) :
    originalNode4 v N Y Z = selectedMatrix130 v N Y 44 34 := by
  simp [selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat, literalShape,
    literalNumerator, literalDenominator, originalNode4, p8, p9]
  <;> congr 1 <;> ring

theorem shape7_alias (v N Y Z : K) :
    originalNode7 v N Y Z = selectedMatrix130 v N Y 120 34 := by
  simp [selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat, literalShape,
    literalNumerator, literalDenominator, originalNode7, p18, p19]
  <;> congr 1 <;> ring

theorem column_thirty_four (v N Y Z : K) :
    (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 34 =
      value2 v N Z * selectedMatrix130 v N Y 44 34 +
      value16 v N Z * selectedMatrix130 v N Y 120 34 := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [row, selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp

theorem actual_quotient_terms (v N Y Z : K) :
    PhysicalSecondScalarAssembly811.momentRow v N Y (row v N Z) 34 =
      originalNode5 v N Y Z + originalNode8 v N Y Z := by
  unfold PhysicalSecondScalarAssembly811.momentRow
  rw [column_thirty_four]
  simp only [originalNode5, originalNode8, quotient3_alias, quotient6_alias,
    shape4_alias, shape7_alias]
#print axioms actual_quotient_terms
end JonesRec.Holonomic.PhysicalSecondClass34QuotientBinding811
