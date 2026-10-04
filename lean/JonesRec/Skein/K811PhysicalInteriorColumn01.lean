import JonesRec.Skein.K811PhysicalInteriorModel
namespace JonesRec.Skein.K811PhysicalInteriorColumn01
open K811PhysicalInteriorModel K811PhysicalOriginalFluxTransport
open Holonomic.ThirdSourceMoments811
open Holonomic.PhysicalSecondSelectedM811.Assembly
open Holonomic.PhysicalSecondSelectedM811.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem moment_column (v N Y Z : K) : Matrix.vecMul (K811PhysicalColorRowLiterals.literalQuotient130 v N Z) (selectedMatrix130 v N Y) 1 = momentSparse44 v N Y Z 1 := by
  rw [actual_quotient_vector]
  norm_num [Matrix.vecMul,dotProduct,quotientVector130,selectedMatrix130,momentCoordinates,originalKeep130,finProdFinEquiv,Fin.divNat,Fin.modNat,Fin.sum_univ_succ,Matrix.cons_val,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.succ,momentSparse44]
  <;> ring!
#print axioms moment_column
theorem flux_column (v N T Y Z : K) : Matrix.vecMul (originalFlux32 v N T Z) (selectedMatrix v N Y Z) 1 = fluxSparse44 v N T Y Z 1 := by
  rw [originalFlux32_eq]
  norm_num [Matrix.vecMul,dotProduct,explicitFlux32,selectedMatrix,fluxSparse44,Option.elim,Fin.sum_univ_succ,Matrix.cons_val,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.succ,row02,rowIds02,row03,rowIds03,row06,rowIds06,row07,rowIds07,row08,rowIds08,row09,rowIds09,row10,rowIds10,row11,rowIds11,row12,rowIds12,row13,rowIds13,row14,rowIds14,row15,rowIds15,row18,rowIds18,row19,rowIds19,row22,rowIds22,row23,rowIds23,row26,rowIds26,row27,rowIds27,row28,rowIds28,row29,rowIds29,row30,rowIds30,row31,rowIds31,row32,rowIds32,row33,rowIds33,row34,rowIds34,row35,rowIds35,row38,rowIds38,row39,rowIds39,row40,rowIds40,row41,rowIds41,row42,rowIds42,row43,rowIds43]
  <;> ring!
#print axioms flux_column
end
end JonesRec.Skein.K811PhysicalInteriorColumn01
