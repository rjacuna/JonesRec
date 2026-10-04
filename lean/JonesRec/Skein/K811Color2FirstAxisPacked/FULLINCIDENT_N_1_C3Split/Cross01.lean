import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Data
namespace JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
theorem cross01 {K : Type*} [CommRing K] (xs : Fin 4 → K) :
    eval xs (crossTerm (originalNumeratorCircuits 1)
      (originalDenominatorCircuits 1) originalCommon (originalClearedCircuits 1))=0 := by
  exact check_sound _ 71 65536 [65536] 0 (by decide) xs
#print axioms cross01
end JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split
