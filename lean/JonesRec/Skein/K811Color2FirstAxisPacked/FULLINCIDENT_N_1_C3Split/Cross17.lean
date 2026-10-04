import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Data
namespace JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
theorem cross17 {K : Type*} [CommRing K] (xs : Fin 4 → K) :
    eval xs (crossTerm (originalNumeratorCircuits 17)
      (originalDenominatorCircuits 17) originalCommon (originalClearedCircuits 17))=0 := by
  exact check_sound _ 71 131072 [131072] 0 (by decide) xs
#print axioms cross17
end JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split
