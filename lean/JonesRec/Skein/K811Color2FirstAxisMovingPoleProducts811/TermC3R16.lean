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
theorem original_term3_16_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits 16) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits 16) = termMeaning v N X Y 3 16 := by
  have ha := K811Color2FirstAxisC3DenominatorGuards811.original_nonzero v N X Y hF (16 : Fin 19)
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p19 ≠ 0 at ha
  have hb := coefficient_denominator_nonzero v N X Y hF (10 : Fin 13)
  change coefficientDenominator10 v N Y ≠ 0 at hb
  have hc : ((-1 : K) + (1 : K) * v^4 * N^2 * X^1) ≠ 0 := by
    have he : ((-1 : K) + (1 : K) * v^4 * N^2 * X^1) = (1 : K) * (factorValue v N X Y 0)^1 := by simp [factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (hF 0)))
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p9 / eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p19 = -(coefficientNumerator10 v N Y / coefficientDenominator10 v N Y) *
    (((1 : K) * v^4 * N^2) / ((-1 : K) + (1 : K) * v^4 * N^2 * X^1))
  apply neg_product_fraction _ _ _ _ _ _ ha hb hc
  simp only [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p19,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p19_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p19_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p19_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p19_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p9,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p9_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p9_chunk1,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,coefficientNumerator10,coefficientDenominator10]
  all_goals ring
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_term3_16_alias
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
