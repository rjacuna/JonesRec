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
theorem original_term1_2_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalNumeratorCircuits 2) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalDenominatorCircuits 2) = termMeaning v N X Y 1 2 := by
  have ha := K811Color2FirstAxisC1DenominatorGuards811.original_nonzero v N X Y hF (2 : Fin 19)
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p9 ≠ 0 at ha
  have hb := shifted_denominator_nonzero v N X Y hF (1 : Fin 4)
  change shiftedDenominator1 v N X Y ≠ 0 at hb
  have hc := denominator_nonzero v N X Y hF (1 : Fin 4) (1 : Fin 4)
  change denominator11 v N X Y ≠ 0 at hc
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p3 / eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p9 = -(shiftedNumerator1 v N X Y / shiftedDenominator1 v N X Y) *
    (numerator11 v N X Y / denominator11 v N X Y)
  apply neg_product_fraction _ _ _ _ _ _ ha hb hc
  simp only [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p3_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p3_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p9,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p9_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p9_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p9_chunk2,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,shiftedNumerator1,shiftedDenominator1,numerator11,denominator11]
  all_goals ring
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_term1_2_alias
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
