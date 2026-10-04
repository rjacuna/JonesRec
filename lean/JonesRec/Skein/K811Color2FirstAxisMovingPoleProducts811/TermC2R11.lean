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
theorem original_term2_11_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalNumeratorCircuits 11) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalDenominatorCircuits 11) = termMeaning v N X Y 2 11 := by
  have ha := K811Color2FirstAxisC2DenominatorGuards811.original_nonzero v N X Y hF (11 : Fin 19)
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p13 ≠ 0 at ha
  have hb := coefficient_denominator_nonzero v N X Y hF (5 : Fin 13)
  change coefficientDenominator5 v N Y ≠ 0 at hb
  have hc : ((1 : K)) ≠ 0 := by norm_num
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p6 / eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p13 = -(coefficientNumerator5 v N Y / coefficientDenominator5 v N Y) *
    (((1 : K)) / ((1 : K)))
  apply neg_product_fraction _ _ _ _ _ _ ha hb hc
  simp only [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p13,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p6_chunk0,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,coefficientNumerator5,coefficientDenominator5]
  all_goals ring
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_term2_11_alias
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
