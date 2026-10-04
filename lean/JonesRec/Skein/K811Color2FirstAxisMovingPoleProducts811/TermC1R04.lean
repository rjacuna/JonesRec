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
theorem original_term1_4_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalNumeratorCircuits 4) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalDenominatorCircuits 4) = termMeaning v N X Y 1 4 := by
  simp [termMeaning,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalNumeratorCircuits,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalDenominatorCircuits,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p10,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p4,eval,shiftedFlux,savedIncident,numerator,denominator,numerator31,denominator31]
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_term1_4_alias
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
