import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross00
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross01
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross02
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross03
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross04
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross05
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross06
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross07
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross08
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross09
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross10
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross11
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross12
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross13
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross14
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross15
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross16
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross17
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Cross18
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Sum
namespace JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 4 → K) :
    ∀ i, eval xs (crossTerm (originalNumeratorCircuits i)
      (originalDenominatorCircuits i) originalCommon (originalClearedCircuits i))=0 := by
  intro i
  fin_cases i
  · exact cross00 xs
  · exact cross01 xs
  · exact cross02 xs
  · exact cross03 xs
  · exact cross04 xs
  · exact cross05 xs
  · exact cross06 xs
  · exact cross07 xs
  · exact cross08 xs
  · exact cross09 xs
  · exact cross10 xs
  · exact cross11 xs
  · exact cross12 xs
  · exact cross13 xs
  · exact cross14 xs
  · exact cross15 xs
  · exact cross16 xs
  · exact cross17 xs
  · exact cross18 xs
theorem original_rational_algebra {K : Type*} [Field K] (xs : Fin 4 → K)
    (hden : ∀ i, eval xs (originalDenominatorCircuits i) ≠ 0)
    (hcommon : eval xs originalCommon ≠ 0) :
    ∑ i, eval xs (originalNumeratorCircuits i) / eval xs (originalDenominatorCircuits i) = 0 :=
  sum_eq_zero_of_cross xs originalNumeratorCircuits originalDenominatorCircuits
    originalClearedCircuits originalCommon hden hcommon (cross_zero xs) (cleared_sum_zero xs)

#print axioms cross_zero
#print axioms original_rational_algebra
end JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split
