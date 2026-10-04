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
theorem original_term3_4_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits 4) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits 4) = termMeaning v N X Y 3 4 := by
  have ha := K811Color2FirstAxisC3DenominatorGuards811.original_nonzero v N X Y hF (4 : Fin 19)
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15 ≠ 0 at ha
  have hb := shifted_denominator_nonzero v N X Y hF (3 : Fin 4)
  change shiftedDenominator3 v N X Y ≠ 0 at hb
  have hc := denominator_nonzero v N X Y hF (3 : Fin 4) (3 : Fin 4)
  change denominator33 v N X Y ≠ 0 at hc
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5 / eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15 = -(shiftedNumerator3 v N X Y / shiftedDenominator3 v N X Y) *
    (numerator33 v N X Y / denominator33 v N X Y)
  apply neg_product_fraction _ _ _ _ _ _ ha hb hc
  simp only [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk10,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk11,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk12,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk13,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk14,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk15,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk16,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk17,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk18,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk7,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk8,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk9,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk10,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk11,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk12,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk13,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk14,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk15,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk16,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk17,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk18,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk19,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk20,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk21,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk22,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk23,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk24,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk25,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk26,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk27,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk28,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk7,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk8,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p5_chunk9,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,shiftedNumerator3,shiftedDenominator3,numerator33,denominator33]
  all_goals ring
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_term3_4_alias
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
