import JonesRec.Holonomic.PhysicalSecondQuotientContraction811
namespace JonesRec.Holonomic.PhysicalSecondClass38QuotientBinding811
open PhysicalSecondQuotientRow811 ThirdSourceMoments811
variable {K : Type*} [Field K]
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
theorem moment_38_zero (v N Y Z : K) :
    PhysicalSecondScalarAssembly811.momentRow v N Y (row v N Z) 38 = 0 := by
  unfold PhysicalSecondScalarAssembly811.momentRow
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [row, selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp
#print axioms moment_38_zero
theorem moment_39_zero (v N Y Z : K) :
    PhysicalSecondScalarAssembly811.momentRow v N Y (row v N Z) 39 = 0 := by
  unfold PhysicalSecondScalarAssembly811.momentRow
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [row, selectedMatrix130, momentCoordinates, originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp
#print axioms moment_39_zero
end JonesRec.Holonomic.PhysicalSecondClass38QuotientBinding811
