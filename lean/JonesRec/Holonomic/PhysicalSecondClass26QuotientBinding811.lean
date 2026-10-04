import JonesRec.Skein.K811PhysicalSecondLocal26Assembly811
import JonesRec.Holonomic.PhysicalSecondQuotientContraction811
namespace JonesRec.Holonomic.PhysicalSecondClass26QuotientBinding811
open JonesRec.Skein.K811PhysicalSecondLocal26Data811 PhysicalSecondQuotientRow811 ThirdSourceMoments811
variable {K : Type*} [Field K]
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
theorem quotient3_alias (v N Y Z : K) :
    originalNode2 v N Y Z = value9 v N Z := by
  unfold originalNode2 p2 p3 value9 numerator9 denominator9
  congr 1 <;> ring

theorem quotient6_alias (v N Y Z : K) :
    originalNode5 v N Y Z = value18 v N Z := by
  unfold originalNode5 p12 p13 value18 numerator18 denominator18
  congr 1 <;> ring

theorem shape4_alias (v N Y Z : K) :
    originalNode3 v N Y Z = selectedMatrix130 v N Y 76 26 := by
  simp [selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat, literalShape,
    literalNumerator, literalDenominator, originalNode3, p5, p6]
  <;> congr 1 <;> ring

theorem shape7_alias (v N Y Z : K) :
    originalNode6 v N Y Z = selectedMatrix130 v N Y 112 26 := by
  simp [selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat, literalShape,
    literalNumerator, literalDenominator, originalNode6, p15, p16]
  <;> congr 1 <;> ring

theorem column_twenty_six (v N Y Z : K) :
    (Matrix.vecMul (row v N Z) (selectedMatrix130 v N Y)) 26 =
      value9 v N Z * selectedMatrix130 v N Y 76 26 +
      value18 v N Z * selectedMatrix130 v N Y 112 26 := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [row, selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp

theorem actual_quotient_terms (v N Y Z : K) :
    PhysicalSecondScalarAssembly811.momentRow v N Y (row v N Z) 26 =
      originalNode4 v N Y Z + originalNode7 v N Y Z := by
  unfold PhysicalSecondScalarAssembly811.momentRow
  rw [column_twenty_six]
  simp only [originalNode4, originalNode7, quotient3_alias, quotient6_alias,
    shape4_alias, shape7_alias]
#print axioms actual_quotient_terms
end JonesRec.Holonomic.PhysicalSecondClass26QuotientBinding811
