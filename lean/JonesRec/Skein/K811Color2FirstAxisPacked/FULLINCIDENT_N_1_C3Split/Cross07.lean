import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Data
namespace JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
theorem cross07 {K : Type*} [CommRing K] (xs : Fin 4 → K) :
    eval xs (crossTerm (originalNumeratorCircuits 7)
      (originalDenominatorCircuits 7) originalCommon (originalClearedCircuits 7))=0 := by
  change eval xs (crossTerm p7 p17 originalCommon p7)=0
  simp [crossTerm,p7,eval]
#print axioms cross07
end JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split
