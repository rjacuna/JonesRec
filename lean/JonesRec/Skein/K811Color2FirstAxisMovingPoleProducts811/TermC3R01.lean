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
theorem original_term3_1_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits 1) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits 1) = termMeaning v N X Y 3 1 := by
  have ha := K811Color2FirstAxisC3DenominatorGuards811.original_nonzero v N X Y hF (1 : Fin 19)
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13 ≠ 0 at ha
  have hb := shifted_denominator_nonzero v N X Y hF (0 : Fin 4)
  change shiftedDenominator0 v N X Y ≠ 0 at hb
  have hc := denominator_nonzero v N X Y hF (0 : Fin 4) (3 : Fin 4)
  change denominator03 v N X Y ≠ 0 at hc
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p2 / eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13 = -(shiftedNumerator0 v N X Y / shiftedDenominator0 v N X Y) *
    (numerator03 v N X Y / denominator03 v N X Y)
  apply neg_product_fraction _ _ _ _ _ _ ha hb hc
  simp only [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk10,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk11,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk12,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk13,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk14,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk15,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk16,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk7,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk8,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk9,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p2_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p2_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p2_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p2_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p2_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p2_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p2_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p2_chunk7,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p2_chunk8,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,shiftedNumerator0,shiftedDenominator0,numerator03,denominator03]
  all_goals ring
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_term3_1_alias
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
