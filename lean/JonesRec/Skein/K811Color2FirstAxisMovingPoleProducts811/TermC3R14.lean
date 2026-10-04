import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.Core
namespace JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
open Recon.PolynomialCircuit K811Color2FirstAxisFactorDomain811
open K811Color2FirstAxisSavedIncident811 K811Color2FirstAxisSavedBasis811
open K811Color2FirstAxisOriginalVector811
open Holonomic.Boundary13State811 (tailBits)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
theorem original_term3_14_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits 14) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits 14) = termMeaning v N X Y 3 14 := by
  have ha := K811Color2FirstAxisC3DenominatorGuards811.original_nonzero v N X Y hF (14 : Fin 19)
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18 ≠ 0 at ha
  have hb := coefficient_denominator_nonzero v N X Y hF (8 : Fin 13)
  change coefficientDenominator8 v N Y ≠ 0 at hb
  have hc : ((1 : K)) ≠ 0 := by norm_num
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p8 / eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18 = -(coefficientNumerator8 v N Y / coefficientDenominator8 v N Y) *
    (((1 : K)) / ((1 : K)))
  apply neg_product_fraction _ _ _ _ _ _ ha hb hc
  simp only [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p8,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p8_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p8_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p8_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p8_chunk3,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,coefficientNumerator8,coefficientDenominator8]
  all_goals ring
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_term3_14_alias
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
