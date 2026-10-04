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
theorem original_term3_3_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits 3) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits 3) = termMeaning v N X Y 3 3 := by
  have ha := K811Color2FirstAxisC3DenominatorGuards811.original_nonzero v N X Y hF (3 : Fin 19)
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14 ≠ 0 at ha
  have hb := shifted_denominator_nonzero v N X Y hF (2 : Fin 4)
  change shiftedDenominator2 v N X Y ≠ 0 at hb
  have hc := denominator_nonzero v N X Y hF (2 : Fin 4) (3 : Fin 4)
  change denominator23 v N X Y ≠ 0 at hc
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p4 / eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14 = -(shiftedNumerator2 v N X Y / shiftedDenominator2 v N X Y) *
    (numerator23 v N X Y / denominator23 v N X Y)
  apply neg_product_fraction _ _ _ _ _ _ ha hb hc
  simp only [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk7,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk8,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p4_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p4_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p4_chunk10,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p4_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p4_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p4_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p4_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p4_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p4_chunk7,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p4_chunk8,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p4_chunk9,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,shiftedNumerator2,shiftedDenominator2,numerator23,denominator23]
  all_goals ring
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_term3_3_alias
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
