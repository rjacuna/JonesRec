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
theorem original_term3_15_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits 15) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits 15) = termMeaning v N X Y 3 15 := by
  simp [termMeaning,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p7,eval,savedCoefficient,savedBasis,K811Color2FirstAxisSavedBasis811.literal0,K811Color2FirstAxisSavedBasis811.literal1,K811Color2FirstAxisSavedBasis811.literal2,K811Color2FirstAxisSavedBasis811.literal3,K811Color2FirstAxisSavedBasis811.literal4,K811Color2FirstAxisSavedBasis811.literal5,coefficientNumerator9]
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_term3_15_alias
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
