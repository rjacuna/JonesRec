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
theorem original_term3_17_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits 17) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits 17) = termMeaning v N X Y 3 17 := by
  have ha := K811Color2FirstAxisC3DenominatorGuards811.original_nonzero v N X Y hF (17 : Fin 19)
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20 ≠ 0 at ha
  have hb := coefficient_denominator_nonzero v N X Y hF (11 : Fin 13)
  change coefficientDenominator11 v N Y ≠ 0 at hb
  have hc : ((-1 : K) + (1 : K) * v^2 * X^1) ≠ 0 := by
    have he : ((-1 : K) + (1 : K) * v^2 * X^1) = (1 : K) * (factorValue v N X Y 4)^1 := by simp [factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (hF 4)))
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p10 / eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20 = -(coefficientNumerator11 v N Y / coefficientDenominator11 v N Y) *
    (((1 : K) * v^2) / ((-1 : K) + (1 : K) * v^2 * X^1))
  apply neg_product_fraction _ _ _ _ _ _ ha hb hc
  simp only [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p10,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p10_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p10_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p10_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p10_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p10_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p10_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk7,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,coefficientNumerator11,coefficientDenominator11]
  all_goals ring
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_term3_17_alias
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
