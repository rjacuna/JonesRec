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
theorem original_term2_13_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalNumeratorCircuits 13) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalDenominatorCircuits 13) = termMeaning v N X Y 2 13 := by
  have ha := K811Color2FirstAxisC2DenominatorGuards811.original_nonzero v N X Y hF (13 : Fin 19)
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p15 ≠ 0 at ha
  have hb := coefficient_denominator_nonzero v N X Y hF (7 : Fin 13)
  change coefficientDenominator7 v N Y ≠ 0 at hb
  have hc : ((-1 : K) + (1 : K) * v^2 * X^1) ≠ 0 := by
    have he : ((-1 : K) + (1 : K) * v^2 * X^1) = (1 : K) * (factorValue v N X Y 4)^1 := by simp [factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (hF 4)))
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p8 / eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p15 = -(coefficientNumerator7 v N Y / coefficientDenominator7 v N Y) *
    (((1 : K) * v^2) / ((-1 : K) + (1 : K) * v^2 * X^1))
  apply neg_product_fraction _ _ _ _ _ _ ha hb hc
  simp only [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p15,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p15_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p8,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,coefficientNumerator7,coefficientDenominator7]
  all_goals ring
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_term2_13_alias
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
