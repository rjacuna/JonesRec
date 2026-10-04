import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Data
namespace JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
theorem cross02 {K : Type*} [CommRing K] (xs : Fin 4 → K) :
    eval xs (crossTerm (originalNumeratorCircuits 2)
      (originalDenominatorCircuits 2) originalCommon (originalClearedCircuits 2))=0 := by
  exact check_sound _ 67 65536 [65536] 0 (by decide) xs
#print axioms cross02
end JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split
