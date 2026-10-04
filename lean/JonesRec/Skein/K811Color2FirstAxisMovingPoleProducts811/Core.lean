import JonesRec.Skein.K811Color2FirstAxisOriginalActual811
import JonesRec.Skein.K811Color2FirstAxisOriginalVector811
import JonesRec.Skein.K811Color2FirstAxisSourceAliases811
import JonesRec.Skein.K811Color2FirstAxisSavedIncident811
import JonesRec.Skein.K811Color2FirstAxisSavedBasis811
/-! Exact product meanings of the retained balance, bundle SHA256 90f758921a08bd2895ad7765eaab4dcd63d9f759f05f9482563bbc867523a5b4.
The checked nineteen-term laws are reused; no Ann or source-zero premise. -/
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
def coefficientNumerator0 (v N Y : K) : K := (1 : K) * v^2 + (-1 : K) * v^2 * Y^1 + (-1 : K) * v^10 * N^4 + (1 : K) * v^10 * N^4 * Y^1
def coefficientDenominator0 (v N Y : K) : K := (-1 : K) * Y^1 + (1 : K) * v^4 * N^2
def coefficientNumerator1 (v N Y : K) : K := (1 : K) + (-1 : K) * Y^1 + (-1 : K) * v^6 * N^4 + (1 : K) * v^6 * N^4 * Y^1 + (-1 : K) * v^8 * N^4 + (1 : K) * v^8 * N^4 * Y^1 + (-1 : K) * v^10 * N^6 + (1 : K) * v^14 * N^8
def coefficientDenominator1 (v N Y : K) : K := (-1 : K) * v^2 * N^2 * Y^1 + (1 : K) * v^6 * N^4
def coefficientNumerator2 (v N Y : K) : K := (1 : K) * v^2 * Y^1 + (-1 : K) * v^6 * N^2 + (-1 : K) * v^6 * N^2 * Y^1 + (1 : K) * v^8 * N^4 + (-1 : K) * v^8 * N^4 * Y^1 + (1 : K) * v^10 * N^4 + (1 : K) * v^12 * N^6 + (-1 : K) * v^16 * N^8
def coefficientDenominator2 (v N Y : K) : K := (1 : K) * Y^1 + (-1 : K) * v^4 * N^2 + (-1 : K) * v^6 * N^4 * Y^1 + (1 : K) * v^10 * N^6
def coefficientNumerator3 (v N Y : K) : K := (0 : K)
def coefficientDenominator3 (v N Y : K) : K := (1 : K)
def coefficientNumerator4 (v N Y : K) : K := (1 : K) * Y^1 + (-1 : K) * v^4 * N^2 + (-1 : K) * v^4 * N^2 * Y^1 + (1 : K) * v^6 * N^4 + (-1 : K) * v^6 * N^4 * Y^1 + (1 : K) * v^8 * N^4 + (1 : K) * v^10 * N^6 + (-1 : K) * v^14 * N^8
def coefficientDenominator4 (v N Y : K) : K := (1 : K) * v^2 * N^2 * Y^1 + (-1 : K) * v^6 * N^4
def coefficientNumerator5 (v N Y : K) : K := (-1 : K) * v^2 + (1 : K) * v^2 * Y^1 + (1 : K) * v^8 * N^4 + (-1 : K) * v^8 * N^4 * Y^1 + (1 : K) * v^10 * N^4 + (-1 : K) * v^10 * N^4 * Y^1 + (-1 : K) * v^12 * N^6 + (1 : K) * v^12 * N^6 * Y^1
def coefficientDenominator5 (v N Y : K) : K := (1 : K) * Y^1 + (-1 : K) * v^4 * N^2 + (-1 : K) * v^6 * N^4 * Y^1 + (1 : K) * v^10 * N^6
def coefficientNumerator6 (v N Y : K) : K := (-1 : K) + (1 : K) * Y^1 + (1 : K) * v^6 * N^4 + (-1 : K) * v^6 * N^4 * Y^1 + (1 : K) * v^8 * N^4 + (-1 : K) * v^8 * N^4 * Y^1
def coefficientDenominator6 (v N Y : K) : K := (1 : K) * v^2 * N^2 * Y^1 + (-1 : K) * v^6 * N^4
def coefficientNumerator7 (v N Y : K) : K := (-1 : K) * v^10 * N^6 + (1 : K) * v^10 * N^6 * Y^1 + (1 : K) * v^14 * N^8 + (-1 : K) * v^14 * N^8 * Y^1
def coefficientDenominator7 (v N Y : K) : K := (1 : K) * Y^1 + (-1 : K) * v^4 * N^2 + (-1 : K) * v^6 * N^4 * Y^1 + (1 : K) * v^10 * N^6
def coefficientNumerator8 (v N Y : K) : K := (-1 : K) * v^2 * Y^1 + (1 : K) * v^6 * N^2 + (1 : K) * v^6 * N^2 * Y^1 + (-2 : K) * v^8 * N^4 + (1 : K) * v^8 * N^4 * Y^1 + (-1 : K) * v^10 * N^4 + (2 : K) * v^10 * N^4 * Y^1 + (2 : K) * v^10 * N^6 + (-2 : K) * v^12 * N^6 + (-2 : K) * v^12 * N^6 * Y^1 + (-2 : K) * v^14 * N^6 + (3 : K) * v^14 * N^8 + (-1 : K) * v^14 * N^8 * Y^1 + (6 : K) * v^16 * N^8 + (-1 : K) * v^16 * N^8 * Y^1 + (-2 : K) * v^16 * N^10 + (-4 : K) * v^18 * N^10 + (2 : K) * v^20 * N^10 + (-2 : K) * v^20 * N^10 * Y^1 + (1 : K) * v^20 * N^12 + (1 : K) * v^20 * N^12 * Y^1 + (-3 : K) * v^22 * N^12 + (3 : K) * v^22 * N^12 * Y^1 + (1 : K) * v^24 * N^14 + (-1 : K) * v^24 * N^14 * Y^1
def coefficientDenominator8 (v N Y : K) : K := (-1 : K) * Y^1 + (1 : K) * v^4 * N^2 + (-1 : K) * v^4 * N^2 * Y^1 + (3 : K) * v^6 * N^4 * Y^1 + (1 : K) * v^8 * N^4 + (-3 : K) * v^10 * N^6 + (3 : K) * v^10 * N^6 * Y^1 + (-3 : K) * v^12 * N^8 * Y^1 + (-3 : K) * v^14 * N^8 + (3 : K) * v^16 * N^10 + (-3 : K) * v^16 * N^10 * Y^1 + (1 : K) * v^18 * N^12 * Y^1 + (3 : K) * v^20 * N^12 + (-1 : K) * v^22 * N^14 + (1 : K) * v^22 * N^14 * Y^1 + (-1 : K) * v^26 * N^16
def coefficientNumerator9 (v N Y : K) : K := (0 : K)
def coefficientDenominator9 (v N Y : K) : K := (1 : K)
def coefficientNumerator10 (v N Y : K) : K := (-1 : K) * Y^1 + (1 : K) * v^4 * N^2 + (-1 : K) * v^6 * N^4 + (2 : K) * v^6 * N^4 * Y^1 + (1 : K) * v^8 * N^4 * Y^1 + (-3 : K) * v^10 * N^6 + (1 : K) * v^10 * N^6 * Y^1 + (-1 : K) * v^12 * N^6 + (1 : K) * v^12 * N^8 + (-1 : K) * v^12 * N^8 * Y^1 + (1 : K) * v^14 * N^8 + (1 : K) * v^16 * N^10 + (-1 : K) * v^16 * N^10 * Y^1 + (1 : K) * v^18 * N^10 + (-1 : K) * v^18 * N^10 * Y^1
def coefficientDenominator10 (v N Y : K) : K := (-1 : K) * v^2 * N^2 * Y^1 + (1 : K) * v^6 * N^4 + (-1 : K) * v^6 * N^4 * Y^1 + (1 : K) * v^8 * N^6 * Y^1 + (1 : K) * v^10 * N^6 + (-1 : K) * v^12 * N^8 + (1 : K) * v^12 * N^8 * Y^1 + (-1 : K) * v^16 * N^10
def coefficientNumerator11 (v N Y : K) : K := (2 : K) * v^4 * N^2 * Y^1 + (-2 : K) * v^6 * N^4 + (-3 : K) * v^6 * N^4 * Y^1 + (-2 : K) * v^8 * N^4 + (3 : K) * v^8 * N^6 + (5 : K) * v^10 * N^6 + (-2 : K) * v^10 * N^6 * Y^1 + (-2 : K) * v^12 * N^6 * Y^1 + (-1 : K) * v^12 * N^8 + (3 : K) * v^12 * N^8 * Y^1 + (6 : K) * v^14 * N^8 + (4 : K) * v^14 * N^8 * Y^1 + (-3 : K) * v^14 * N^10 + (2 : K) * v^16 * N^8 + (-14 : K) * v^16 * N^10 + (-8 : K) * v^18 * N^10 + (-1 : K) * v^18 * N^10 * Y^1 + (6 : K) * v^18 * N^12 + (8 : K) * v^20 * N^12 + (2 : K) * v^20 * N^12 * Y^1 + (-1 : K) * v^22 * N^12 + (2 : K) * v^22 * N^12 * Y^1 + (-3 : K) * v^22 * N^14 * Y^1 + (5 : K) * v^24 * N^14 + (-6 : K) * v^24 * N^14 * Y^1 + (-3 : K) * v^26 * N^16 + (3 : K) * v^26 * N^16 * Y^1 + (-1 : K) * v^28 * N^16 + (1 : K) * v^28 * N^16 * Y^1
def coefficientDenominator11 (v N Y : K) : K := (-1 : K) * Y^1 + (1 : K) * v^4 * N^2 + (-1 : K) * v^4 * N^2 * Y^1 + (3 : K) * v^6 * N^4 * Y^1 + (1 : K) * v^8 * N^4 + (-3 : K) * v^10 * N^6 + (3 : K) * v^10 * N^6 * Y^1 + (-3 : K) * v^12 * N^8 * Y^1 + (-3 : K) * v^14 * N^8 + (3 : K) * v^16 * N^10 + (-3 : K) * v^16 * N^10 * Y^1 + (1 : K) * v^18 * N^12 * Y^1 + (3 : K) * v^20 * N^12 + (-1 : K) * v^22 * N^14 + (1 : K) * v^22 * N^14 * Y^1 + (-1 : K) * v^26 * N^16
def coefficientNumerator12 (v N Y : K) : K := (1 : K) * v^2 * N^2 * Y^1 + (-1 : K) * v^4 * N^4 + (-1 : K) * v^4 * N^4 * Y^1 + (-1 : K) * v^6 * N^4 + (-1 : K) * v^6 * N^4 * Y^1 + (1 : K) * v^6 * N^6 + (3 : K) * v^8 * N^6 + (1 : K) * v^10 * N^6 + (-1 : K) * v^10 * N^6 * Y^1 + (-1 : K) * v^10 * N^8 + (1 : K) * v^10 * N^8 * Y^1 + (1 : K) * v^12 * N^8 + (2 : K) * v^12 * N^8 * Y^1 + (-1 : K) * v^12 * N^10 + (1 : K) * v^14 * N^8 + (1 : K) * v^14 * N^8 * Y^1 + (-5 : K) * v^14 * N^10 + (-1 : K) * v^14 * N^10 * Y^1 + (-6 : K) * v^16 * N^10 + (-1 : K) * v^16 * N^10 * Y^1 + (3 : K) * v^16 * N^12 + (-1 : K) * v^18 * N^10 + (7 : K) * v^18 * N^12 + (1 : K) * v^18 * N^12 * Y^1 + (2 : K) * v^20 * N^12 + (1 : K) * v^20 * N^12 * Y^1 + (-2 : K) * v^20 * N^14 + (-1 : K) * v^20 * N^14 * Y^1 + (-3 : K) * v^22 * N^14 * Y^1 + (1 : K) * v^24 * N^14 + (-1 : K) * v^24 * N^14 * Y^1 + (-1 : K) * v^24 * N^16 + (2 : K) * v^24 * N^16 * Y^1 + (-2 : K) * v^26 * N^16 + (2 : K) * v^26 * N^16 * Y^1 + (1 : K) * v^28 * N^18 + (-1 : K) * v^28 * N^18 * Y^1
def coefficientDenominator12 (v N Y : K) : K := (-1 : K) * Y^1 + (1 : K) * v^4 * N^2 + (-1 : K) * v^4 * N^2 * Y^1 + (3 : K) * v^6 * N^4 * Y^1 + (1 : K) * v^8 * N^4 + (-3 : K) * v^10 * N^6 + (3 : K) * v^10 * N^6 * Y^1 + (-3 : K) * v^12 * N^8 * Y^1 + (-3 : K) * v^14 * N^8 + (3 : K) * v^16 * N^10 + (-3 : K) * v^16 * N^10 * Y^1 + (1 : K) * v^18 * N^12 * Y^1 + (3 : K) * v^20 * N^12 + (-1 : K) * v^22 * N^14 + (1 : K) * v^22 * N^14 * Y^1 + (-1 : K) * v^26 * N^16
def savedCoefficient (v N Y : K) : Fin 13 → K := ![coefficientNumerator0 v N Y / coefficientDenominator0 v N Y, coefficientNumerator1 v N Y / coefficientDenominator1 v N Y, coefficientNumerator2 v N Y / coefficientDenominator2 v N Y, coefficientNumerator3 v N Y / coefficientDenominator3 v N Y, coefficientNumerator4 v N Y / coefficientDenominator4 v N Y, coefficientNumerator5 v N Y / coefficientDenominator5 v N Y, coefficientNumerator6 v N Y / coefficientDenominator6 v N Y, coefficientNumerator7 v N Y / coefficientDenominator7 v N Y, coefficientNumerator8 v N Y / coefficientDenominator8 v N Y, coefficientNumerator9 v N Y / coefficientDenominator9 v N Y, coefficientNumerator10 v N Y / coefficientDenominator10 v N Y, coefficientNumerator11 v N Y / coefficientDenominator11 v N Y, coefficientNumerator12 v N Y / coefficientDenominator12 v N Y]
def shiftedNumerator0 (v N X Y : K) : K := (1 : K) * v^8 * N^2 * X^1 + (-1 : K) * v^8 * N^4 + (-1 : K) * v^16 * N^6 * X^1 + (1 : K) * v^16 * N^8
def shiftedDenominator0 (v N X Y : K) : K := (1 : K) * Y^1 + (-1 : K) * v^4 * N^2 + (-1 : K) * v^6 * N^2 * X^1 * Y^1 + (1 : K) * v^10 * N^4 * X^1
def shiftedNumerator1 (v N X Y : K) : K := (-1 : K) * v^12 * N^4 * X^1 * Y^1 + (1 : K) * v^12 * N^6 * Y^1 + (1 : K) * v^14 * N^6 * X^1 + (-1 : K) * v^14 * N^8 + (1 : K) * v^16 * N^6 * X^1 + (-1 : K) * v^16 * N^8 + (-1 : K) * v^18 * N^6 * X^2 + (1 : K) * v^18 * N^8 * X^1 + (1 : K) * v^22 * N^8 * X^2 * Y^1 + (-1 : K) * v^22 * N^10 * X^1 + (-1 : K) * v^22 * N^10 * X^1 * Y^1 + (1 : K) * v^22 * N^12
def shiftedDenominator1 (v N X Y : K) : K := (-1 : K) * Y^1 + (1 : K) * v^4 * N^2 + (1 : K) * v^6 * N^2 * X^1 * Y^1 + (1 : K) * v^6 * N^4 * Y^1 + (-1 : K) * v^10 * N^4 * X^1 + (-1 : K) * v^10 * N^6 + (-1 : K) * v^12 * N^6 * X^1 * Y^1 + (1 : K) * v^16 * N^8 * X^1
def shiftedNumerator2 (v N X Y : K) : K := (-1 : K) * v^8 * N^2 * X^1 + (1 : K) * v^8 * N^4 + (1 : K) * v^14 * N^6 * X^1 + (-1 : K) * v^14 * N^8 + (1 : K) * v^16 * N^6 * X^1 + (-1 : K) * v^16 * N^8 + (-1 : K) * v^18 * N^8 * X^1 + (1 : K) * v^18 * N^10
def shiftedDenominator2 (v N X Y : K) : K := (-1 : K) * Y^1 + (1 : K) * v^4 * N^2 + (1 : K) * v^6 * N^2 * X^1 * Y^1 + (1 : K) * v^6 * N^4 * Y^1 + (-1 : K) * v^10 * N^4 * X^1 + (-1 : K) * v^10 * N^6 + (-1 : K) * v^12 * N^6 * X^1 * Y^1 + (1 : K) * v^16 * N^8 * X^1
def shiftedNumerator3 (v N X Y : K) : K := (-1 : K) * v^18 * N^6 * X^2 + (-1 : K) * v^18 * N^6 * X^2 * Y^1 + (2 : K) * v^18 * N^8 * X^1 + (2 : K) * v^18 * N^8 * X^1 * Y^1 + (-1 : K) * v^18 * N^10 + (-1 : K) * v^18 * N^10 * Y^1 + (1 : K) * v^20 * N^8 * X^2 + (-2 : K) * v^20 * N^10 * X^1 + (1 : K) * v^20 * N^12 + (2 : K) * v^24 * N^10 * X^2 + (1 : K) * v^24 * N^10 * X^2 * Y^1 + (-4 : K) * v^24 * N^12 * X^1 + (-2 : K) * v^24 * N^12 * X^1 * Y^1 + (2 : K) * v^24 * N^14 + (1 : K) * v^24 * N^14 * Y^1 + (1 : K) * v^26 * N^10 * X^2 + (1 : K) * v^26 * N^10 * X^2 * Y^1 + (-2 : K) * v^26 * N^12 * X^1 + (-2 : K) * v^26 * N^12 * X^1 * Y^1 + (-1 : K) * v^26 * N^12 * X^2 + (1 : K) * v^26 * N^14 + (1 : K) * v^26 * N^14 * Y^1 + (2 : K) * v^26 * N^14 * X^1 + (-1 : K) * v^26 * N^16 + (-2 : K) * v^28 * N^12 * X^2 + (-1 : K) * v^28 * N^12 * X^2 * Y^1 + (4 : K) * v^28 * N^14 * X^1 + (2 : K) * v^28 * N^14 * X^1 * Y^1 + (-2 : K) * v^28 * N^16 + (-1 : K) * v^28 * N^16 * Y^1 + (-1 : K) * v^32 * N^14 * X^2 + (2 : K) * v^32 * N^16 * X^1 + (-1 : K) * v^32 * N^18 + (1 : K) * v^34 * N^16 * X^2 + (-2 : K) * v^34 * N^18 * X^1 + (1 : K) * v^34 * N^20
def shiftedDenominator3 (v N X Y : K) : K := (-1 : K) * Y^1 + (1 : K) * v^4 * N^2 + (-1 : K) * v^4 * N^2 * Y^1 + (1 : K) * v^6 * N^2 * X^1 * Y^1 + (3 : K) * v^6 * N^4 * Y^1 + (1 : K) * v^8 * N^4 + (-1 : K) * v^10 * N^4 * X^1 + (1 : K) * v^10 * N^4 * X^1 * Y^1 + (-3 : K) * v^10 * N^6 + (3 : K) * v^10 * N^6 * Y^1 + (-3 : K) * v^12 * N^6 * X^1 * Y^1 + (-3 : K) * v^12 * N^8 * Y^1 + (-1 : K) * v^14 * N^6 * X^1 + (-3 : K) * v^14 * N^8 + (3 : K) * v^16 * N^8 * X^1 + (-3 : K) * v^16 * N^8 * X^1 * Y^1 + (3 : K) * v^16 * N^10 + (-3 : K) * v^16 * N^10 * Y^1 + (3 : K) * v^18 * N^10 * X^1 * Y^1 + (1 : K) * v^18 * N^12 * Y^1 + (3 : K) * v^20 * N^10 * X^1 + (3 : K) * v^20 * N^12 + (-3 : K) * v^22 * N^12 * X^1 + (3 : K) * v^22 * N^12 * X^1 * Y^1 + (-1 : K) * v^22 * N^14 + (1 : K) * v^22 * N^14 * Y^1 + (-1 : K) * v^24 * N^14 * X^1 * Y^1 + (-3 : K) * v^26 * N^14 * X^1 + (-1 : K) * v^26 * N^16 + (1 : K) * v^28 * N^16 * X^1 + (-1 : K) * v^28 * N^16 * X^1 * Y^1 + (1 : K) * v^32 * N^18 * X^1
def shiftedFlux (v N X Y : K) : Fin 4 → K := ![shiftedNumerator0 v N X Y / shiftedDenominator0 v N X Y, shiftedNumerator1 v N X Y / shiftedDenominator1 v N X Y, shiftedNumerator2 v N X Y / shiftedDenominator2 v N X Y, shiftedNumerator3 v N X Y / shiftedDenominator3 v N X Y]
theorem coefficient_denominator_nonzero (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) (i : Fin 13) :
    (![coefficientDenominator0 v N Y, coefficientDenominator1 v N Y, coefficientDenominator2 v N Y, coefficientDenominator3 v N Y, coefficientDenominator4 v N Y, coefficientDenominator5 v N Y, coefficientDenominator6 v N Y, coefficientDenominator7 v N Y, coefficientDenominator8 v N Y, coefficientDenominator9 v N Y, coefficientDenominator10 v N Y, coefficientDenominator11 v N Y, coefficientDenominator12 v N Y] i) ≠ 0 := by
  fin_cases i
  · change coefficientDenominator0 v N Y ≠ 0
    have he : coefficientDenominator0 v N Y = (-1 : K) * (factorValue v N X Y 2)^1 := by
      simp [coefficientDenominator0,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (hF 2)))
  · change coefficientDenominator1 v N Y ≠ 0
    have he : coefficientDenominator1 v N Y = (-1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1 := by
      simp [coefficientDenominator1,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 2)))
  · change coefficientDenominator2 v N Y ≠ 0
    have he : coefficientDenominator2 v N Y = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 := by
      simp [coefficientDenominator2,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2)))
  · change coefficientDenominator3 v N Y ≠ 0
    have he : coefficientDenominator3 v N Y = (1 : K) := by
      simp [coefficientDenominator3] <;> ring
    rw [he]
    exact (by norm_num : (1 : K) ≠ 0)
  · change coefficientDenominator4 v N Y ≠ 0
    have he : coefficientDenominator4 v N Y = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1 := by
      simp [coefficientDenominator4,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 2)))
  · change coefficientDenominator5 v N Y ≠ 0
    have he : coefficientDenominator5 v N Y = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 := by
      simp [coefficientDenominator5,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2)))
  · change coefficientDenominator6 v N Y ≠ 0
    have he : coefficientDenominator6 v N Y = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1 := by
      simp [coefficientDenominator6,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 2)))
  · change coefficientDenominator7 v N Y ≠ 0
    have he : coefficientDenominator7 v N Y = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 := by
      simp [coefficientDenominator7,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2)))
  · change coefficientDenominator8 v N Y ≠ 0
    have he : coefficientDenominator8 v N Y = (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 := by
      simp [coefficientDenominator8,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
  · change coefficientDenominator9 v N Y ≠ 0
    have he : coefficientDenominator9 v N Y = (1 : K) := by
      simp [coefficientDenominator9] <;> ring
    rw [he]
    exact (by norm_num : (1 : K) ≠ 0)
  · change coefficientDenominator10 v N Y ≠ 0
    have he : coefficientDenominator10 v N Y = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 := by
      simp [coefficientDenominator10,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
  · change coefficientDenominator11 v N Y ≠ 0
    have he : coefficientDenominator11 v N Y = (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 := by
      simp [coefficientDenominator11,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
  · change coefficientDenominator12 v N Y ≠ 0
    have he : coefficientDenominator12 v N Y = (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 := by
      simp [coefficientDenominator12,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
theorem shifted_denominator_nonzero (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) (j : Fin 4) :
    (![shiftedDenominator0 v N X Y, shiftedDenominator1 v N X Y, shiftedDenominator2 v N X Y, shiftedDenominator3 v N X Y] j) ≠ 0 := by
  fin_cases j
  · change shiftedDenominator0 v N X Y ≠ 0
    have he : shiftedDenominator0 v N X Y = (-1 : K) * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1 := by
      simp [shiftedDenominator0,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 1)))
  · change shiftedDenominator1 v N X Y ≠ 0
    have he : shiftedDenominator1 v N X Y = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1 := by
      simp [shiftedDenominator1,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 1)))
  · change shiftedDenominator2 v N X Y ≠ 0
    have he : shiftedDenominator2 v N X Y = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1 := by
      simp [shiftedDenominator2,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 1)))
  · change shiftedDenominator3 v N X Y ≠ 0
    have he : shiftedDenominator3 v N X Y = (-1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 1)^1 := by
      simp [shiftedDenominator3,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7))) (pow_ne_zero 1 (hF 1)))
theorem neg_product_fraction (a b c d e f : K)
    (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (h : a*(d*f) = -(c*e)*b) : a/b = -(c/d)*(e/f) := by
  calc
    a/b = -(c*e)/(d*f) := (div_eq_div_iff hb (mul_ne_zero hd hf)).mpr h
    _ = -(c/d)*(e/f) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
theorem shifted_flux_alias (v N X Y : K) (j : Fin 4) :
    shiftedFlux v N X Y j = originalFlux v N (v^2*X) Y (tailBits j).1 (tailBits j).2 := by
  fin_cases j
  · change shiftedNumerator0 v N X Y / shiftedDenominator0 v N X Y =
      K811Color2FirstAxisMovingPole811.flux v N (v^2*X) Y
    unfold K811Color2FirstAxisMovingPole811.flux
    apply congrArg₂ (fun a b : K => a/b)
    · unfold shiftedNumerator0; ring
    · unfold shiftedDenominator0; ring
  · change shiftedNumerator1 v N X Y / shiftedDenominator1 v N X Y =
      eval ![v,N,v^2*X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p5 / eval ![v,N,v^2*X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p11
    apply congrArg₂ (fun a b : K => a/b)
    · simp only [shiftedNumerator1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p5_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p5_chunk1,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val] <;> ring
    · simp only [shiftedDenominator1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p11,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p11_chunk0,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val] <;> ring
  · change shiftedNumerator2 v N X Y / shiftedDenominator2 v N X Y =
      eval ![v,N,v^2*X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p5 / eval ![v,N,v^2*X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p12
    apply congrArg₂ (fun a b : K => a/b)
    · simp only [shiftedNumerator2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p5_chunk0,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val] <;> ring
    · simp only [shiftedDenominator2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p12,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p12_chunk0,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val] <;> ring
  · change shiftedNumerator3 v N X Y / shiftedDenominator3 v N X Y =
      eval ![v,N,v^2*X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6 / eval ![v,N,v^2*X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16
    apply congrArg₂ (fun a b : K => a/b)
    · simp only [shiftedNumerator3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk7,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk8,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val] <;> ring
    · simp only [shiftedDenominator3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk7,eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val] <;> ring
theorem coefficient0_alias (v N Y : K) :
    savedCoefficient v N Y 0 = K811Color2FirstAxisMovingPole811.constant v N Y := by
  change coefficientNumerator0 v N Y / coefficientDenominator0 v N Y = _
  unfold K811Color2FirstAxisMovingPole811.constant
  apply congrArg₂ (fun a b : K => a/b)
  · unfold coefficientNumerator0; ring
  · unfold coefficientDenominator0; ring
theorem coefficient1_alias (v N Y : K) :
    savedCoefficient v N Y 1 = K811Color2FirstAxisMovingPole811.pole_coefficient v N Y := by
  change coefficientNumerator1 v N Y / coefficientDenominator1 v N Y = _
  unfold K811Color2FirstAxisMovingPole811.pole_coefficient
  apply congrArg₂ (fun a b : K => a/b)
  · unfold coefficientNumerator1; ring
  · unfold coefficientDenominator1; ring
theorem incident00_literal (v N X Y : K) :
    savedIncident v N X Y 0 0 = K811Color2FirstAxisLiteral811.literal1 v N X Y := by
  change numerator00 v N X Y / denominator00 v N X Y = _
  unfold K811Color2FirstAxisLiteral811.literal1
  apply congrArg₂ (fun a b : K => a/b)
  · unfold numerator00 K811Color2FirstAxisLiteral811.numerator1; ring
  · unfold denominator00 K811Color2FirstAxisLiteral811.denominator1; ring
def termMeaning (v N X Y : K) (c : Fin 4) : Fin 19 → K := ![K811Color2FirstAxisLiteral811.literal0 v N X Y, -(shiftedFlux v N X Y 0) * savedIncident v N X Y 0 c, -(shiftedFlux v N X Y 1) * savedIncident v N X Y 1 c, -(shiftedFlux v N X Y 2) * savedIncident v N X Y 2 c, -(shiftedFlux v N X Y 3) * savedIncident v N X Y 3 c, originalFlux v N X Y (tailBits c).1 (tailBits c).2, -(savedCoefficient v N Y 0) * savedBasis v N X Y 0 c, -(savedCoefficient v N Y 1) * savedBasis v N X Y 1 c, -(savedCoefficient v N Y 2) * savedBasis v N X Y 2 c, -(savedCoefficient v N Y 3) * savedBasis v N X Y 3 c, -(savedCoefficient v N Y 4) * savedBasis v N X Y 4 c, -(savedCoefficient v N Y 5) * savedBasis v N X Y 5 c, -(savedCoefficient v N Y 6) * savedBasis v N X Y 6 c, -(savedCoefficient v N Y 7) * savedBasis v N X Y 7 c, -(savedCoefficient v N Y 8) * savedBasis v N X Y 8 c, -(savedCoefficient v N Y 9) * savedBasis v N X Y 9 c, -(savedCoefficient v N Y 10) * savedBasis v N X Y 10 c, -(savedCoefficient v N Y 11) * savedBasis v N X Y 11 c, -(savedCoefficient v N Y 12) * savedBasis v N X Y 12 c]
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.shifted_flux_alias
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.coefficient0_alias
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.coefficient1_alias
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.incident00_literal
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
