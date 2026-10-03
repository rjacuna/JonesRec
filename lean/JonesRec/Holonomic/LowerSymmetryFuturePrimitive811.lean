import JonesRec.Holonomic.LowerSymmetryFutureSource811

/-! Original primitive coefficients for the twelve lower symmetry rows with
empty stored upper12. Each raw numerator and denominator is retained literally.
The future quotient is formed before its actual finite-source boundary is tested.
actual_integrated_lower_symmetry_char0_recipe.json: SHA256 9ce001413134a3c449707c60e224cbb96cb4f877edce026bdc484f65f8c06e85.
actual_lower_symmetry_primitive_future_factor_recipe.json: SHA256 4cdc0ce4f5a9f350f65a5e8ab71d3369c6447266eda7c2ca3ba6b029e551b421.
actual_lower_symmetry_primitive_regularized_future_readout.json: SHA256 a45dc9ea650b1a9c778dd256804f786d8b350b164c317533cb7ea18fb1c299df.
-/
namespace JonesRec.Holonomic.LowerSymmetryFuturePrimitive811
open scoped BigOperators
open LowerSymmetryFutureSource811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def originalRowID : Fin 12 → ℕ := ![0,1,4,5,8,9,14,15,18,19,20,21]
def originalFractionID : Fin 34 → ℕ := ![9,10,11,12,13,14,15,16,17,38,39,40,41,42,43,44,45,46,47,48,69,70,85,86,87,88,89,90,91,102,103,104,105,106]

def literalNumerator9 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^0+((-1 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^0
def literalDenominator9 (v N Y : K) : K := ((1 : ℤ) : K)*v^4*N^2*Y^1
def literalQuotientNumerator9 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^0+((-1 : ℤ) : K)*v^4*N^2*Y^0
def literalNumerator10 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^0
def literalDenominator10 (v N Y : K) : K := ((1 : ℤ) : K)*v^8*N^4*Y^1
def literalQuotientNumerator10 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^0
def literalNumerator11 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^2+((-1 : ℤ) : K)*v^2*N^0*Y^2+((-2 : ℤ) : K)*v^2*N^2*Y^1+((2 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^4*N^4*Y^0+((-1 : ℤ) : K)*v^6*N^4*Y^0
def literalDenominator11 (v N Y : K) : K := ((-1 : ℤ) : K)*v^2*N^0*Y^1+((2 : ℤ) : K)*v^4*N^2*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^1+((1 : ℤ) : K)*v^8*N^4*Y^1+((-2 : ℤ) : K)*v^10*N^6*Y^1+((1 : ℤ) : K)*v^12*N^8*Y^1
def literalQuotientNumerator11 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^0+((1 : ℤ) : K)*v^4*N^2*Y^0
def literalNumerator12 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^2+((1 : ℤ) : K)*v^2*N^0*Y^2+((2 : ℤ) : K)*v^2*N^2*Y^1+((-2 : ℤ) : K)*v^4*N^2*Y^1+((-1 : ℤ) : K)*v^4*N^4*Y^0+((1 : ℤ) : K)*v^6*N^4*Y^0
def literalDenominator12 (v N Y : K) : K := ((1 : ℤ) : K)*v^6*N^2*Y^1+((-2 : ℤ) : K)*v^8*N^4*Y^1+((1 : ℤ) : K)*v^10*N^6*Y^1
def literalQuotientNumerator12 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((1 : ℤ) : K)*v^2*N^0*Y^1+((1 : ℤ) : K)*v^2*N^2*Y^0+((-1 : ℤ) : K)*v^4*N^2*Y^0
def literalNumerator13 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((1 : ℤ) : K)*v^2*N^2*Y^0+((1 : ℤ) : K)*v^2*N^2*Y^1+((-1 : ℤ) : K)*v^4*N^4*Y^0
def literalDenominator13 (v N Y : K) : K := ((-1 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^10*N^6*Y^1
def literalQuotientNumerator13 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^0+((1 : ℤ) : K)*v^2*N^2*Y^0
def literalNumerator14 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^0+((-1 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^0
def literalDenominator14 (v N Y : K) : K := ((-1 : ℤ) : K)*v^4*N^0*Y^1+((1 : ℤ) : K)*v^10*N^4*Y^1
def literalQuotientNumerator14 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^0+((-1 : ℤ) : K)*v^4*N^2*Y^0
def literalNumerator15 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^2+((-1 : ℤ) : K)*v^2*N^0*Y^2+((-2 : ℤ) : K)*v^2*N^2*Y^1+((1 : ℤ) : K)*v^2*N^2*Y^2+((2 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^4*N^4*Y^0+((-2 : ℤ) : K)*v^4*N^4*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^0+((-1 : ℤ) : K)*v^6*N^4*Y^2+((1 : ℤ) : K)*v^6*N^6*Y^0+((2 : ℤ) : K)*v^8*N^6*Y^1+((-1 : ℤ) : K)*v^10*N^8*Y^0
def literalDenominator15 (v N Y : K) : K := ((-1 : ℤ) : K)*v^2*N^0*Y^1+((1 : ℤ) : K)*v^4*N^2*Y^1+((2 : ℤ) : K)*v^8*N^4*Y^1+((-2 : ℤ) : K)*v^10*N^6*Y^1+((-1 : ℤ) : K)*v^14*N^8*Y^1+((1 : ℤ) : K)*v^16*N^10*Y^1
def literalQuotientNumerator15 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^0+((1 : ℤ) : K)*v^2*N^2*Y^1+((1 : ℤ) : K)*v^4*N^2*Y^0+((-1 : ℤ) : K)*v^4*N^4*Y^0+((-1 : ℤ) : K)*v^6*N^4*Y^1+((1 : ℤ) : K)*v^8*N^6*Y^0
def literalNumerator16 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^2*Y^2+((1 : ℤ) : K)*v^0*N^4*Y^2+((2 : ℤ) : K)*v^2*N^4*Y^1+((-2 : ℤ) : K)*v^2*N^6*Y^1+((2 : ℤ) : K)*v^4*N^4*Y^2+((-1 : ℤ) : K)*v^4*N^6*Y^0+((-2 : ℤ) : K)*v^4*N^6*Y^2+((1 : ℤ) : K)*v^4*N^8*Y^0+((-4 : ℤ) : K)*v^6*N^6*Y^1+((4 : ℤ) : K)*v^6*N^8*Y^1+((-1 : ℤ) : K)*v^8*N^6*Y^2+((2 : ℤ) : K)*v^8*N^8*Y^0+((1 : ℤ) : K)*v^8*N^8*Y^2+((-2 : ℤ) : K)*v^8*N^10*Y^0+((2 : ℤ) : K)*v^10*N^8*Y^1+((-2 : ℤ) : K)*v^10*N^10*Y^1+((-1 : ℤ) : K)*v^12*N^10*Y^0+((1 : ℤ) : K)*v^12*N^12*Y^0
def literalDenominator16 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-2 : ℤ) : K)*v^2*N^2*Y^1+((1 : ℤ) : K)*v^4*N^4*Y^1+((-2 : ℤ) : K)*v^6*N^4*Y^1+((4 : ℤ) : K)*v^8*N^6*Y^1+((-2 : ℤ) : K)*v^10*N^8*Y^1+((1 : ℤ) : K)*v^12*N^8*Y^1+((-2 : ℤ) : K)*v^14*N^10*Y^1+((1 : ℤ) : K)*v^16*N^12*Y^1
def literalQuotientNumerator16 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^2*Y^1+((1 : ℤ) : K)*v^0*N^4*Y^1+((1 : ℤ) : K)*v^2*N^4*Y^0+((-1 : ℤ) : K)*v^2*N^6*Y^0+((2 : ℤ) : K)*v^4*N^4*Y^1+((-2 : ℤ) : K)*v^4*N^6*Y^1+((-2 : ℤ) : K)*v^6*N^6*Y^0+((2 : ℤ) : K)*v^6*N^8*Y^0+((-1 : ℤ) : K)*v^8*N^6*Y^1+((1 : ℤ) : K)*v^8*N^8*Y^1+((1 : ℤ) : K)*v^10*N^8*Y^0+((-1 : ℤ) : K)*v^10*N^10*Y^0
def literalNumerator17 (v N Y : K) : K := ((-1 : ℤ) : K)*v^3*N^4*Y^2+((1 : ℤ) : K)*v^5*N^4*Y^2+((2 : ℤ) : K)*v^5*N^6*Y^1+((-2 : ℤ) : K)*v^7*N^6*Y^1+((-1 : ℤ) : K)*v^7*N^8*Y^0+((1 : ℤ) : K)*v^9*N^8*Y^0
def literalDenominator17 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((1 : ℤ) : K)*v^2*N^2*Y^1+((2 : ℤ) : K)*v^6*N^4*Y^1+((-2 : ℤ) : K)*v^8*N^6*Y^1+((-1 : ℤ) : K)*v^12*N^8*Y^1+((1 : ℤ) : K)*v^14*N^10*Y^1
def literalQuotientNumerator17 (v N Y : K) : K := ((-1 : ℤ) : K)*v^3*N^4*Y^1+((1 : ℤ) : K)*v^5*N^4*Y^1+((1 : ℤ) : K)*v^5*N^6*Y^0+((-1 : ℤ) : K)*v^7*N^6*Y^0
def literalNumerator38 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((1 : ℤ) : K)*v^2*N^2*Y^0
def literalDenominator38 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1
def literalQuotientNumerator38 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^0
def literalNumerator39 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((1 : ℤ) : K)*v^2*N^2*Y^0+((-1 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^0
def literalDenominator39 (v N Y : K) : K := ((1 : ℤ) : K)*v^4*N^2*Y^1
def literalQuotientNumerator39 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^0+((-1 : ℤ) : K)*v^4*N^2*Y^0
def literalNumerator40 (v N Y : K) : K := ((-1 : ℤ) : K)*v^2*N^2*Y^2+((1 : ℤ) : K)*v^4*N^2*Y^2+((2 : ℤ) : K)*v^4*N^4*Y^1+((-2 : ℤ) : K)*v^6*N^4*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^2+((-1 : ℤ) : K)*v^6*N^6*Y^0+((1 : ℤ) : K)*v^8*N^6*Y^0+((2 : ℤ) : K)*v^8*N^6*Y^1+((-1 : ℤ) : K)*v^10*N^8*Y^0
def literalDenominator40 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((2 : ℤ) : K)*v^2*N^2*Y^1+((-1 : ℤ) : K)*v^4*N^4*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^1+((-2 : ℤ) : K)*v^8*N^6*Y^1+((1 : ℤ) : K)*v^10*N^8*Y^1
def literalQuotientNumerator40 (v N Y : K) : K := ((-1 : ℤ) : K)*v^2*N^2*Y^1+((1 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^4*N^4*Y^0+((-1 : ℤ) : K)*v^6*N^4*Y^0+((-1 : ℤ) : K)*v^6*N^4*Y^1+((1 : ℤ) : K)*v^8*N^6*Y^0
def literalNumerator41 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^2+((-1 : ℤ) : K)*v^2*N^0*Y^2+((-2 : ℤ) : K)*v^2*N^2*Y^1+((2 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^4*N^2*Y^2+((1 : ℤ) : K)*v^4*N^4*Y^0+((-1 : ℤ) : K)*v^6*N^4*Y^0+((-2 : ℤ) : K)*v^6*N^4*Y^1+((1 : ℤ) : K)*v^8*N^6*Y^0
def literalDenominator41 (v N Y : K) : K := ((1 : ℤ) : K)*v^2*N^0*Y^1+((-2 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^1
def literalQuotientNumerator41 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^0+((1 : ℤ) : K)*v^4*N^2*Y^0+((1 : ℤ) : K)*v^4*N^2*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^0
def literalNumerator42 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((1 : ℤ) : K)*v^2*N^2*Y^0+((1 : ℤ) : K)*v^2*N^2*Y^1+((-1 : ℤ) : K)*v^4*N^4*Y^0
def literalDenominator42 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^4*N^2*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^1+((1 : ℤ) : K)*v^10*N^6*Y^1
def literalQuotientNumerator42 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^0+((1 : ℤ) : K)*v^2*N^2*Y^0
def literalNumerator43 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^0
def literalDenominator43 (v N Y : K) : K := ((-1 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^8*N^4*Y^1
def literalQuotientNumerator43 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^0
def literalNumerator44 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^2*Y^1+((1 : ℤ) : K)*v^2*N^4*Y^0
def literalDenominator44 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^1
def literalQuotientNumerator44 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^2*Y^0
def literalNumerator45 (v N Y : K) : K := ((1 : ℤ) : K)*v^2*N^2*Y^2+((-1 : ℤ) : K)*v^4*N^2*Y^2+((-2 : ℤ) : K)*v^4*N^4*Y^1+((1 : ℤ) : K)*v^4*N^4*Y^2+((2 : ℤ) : K)*v^6*N^4*Y^1+((1 : ℤ) : K)*v^6*N^6*Y^0+((-2 : ℤ) : K)*v^6*N^6*Y^1+((-1 : ℤ) : K)*v^8*N^6*Y^0+((-1 : ℤ) : K)*v^8*N^6*Y^2+((1 : ℤ) : K)*v^8*N^8*Y^0+((2 : ℤ) : K)*v^10*N^8*Y^1+((-1 : ℤ) : K)*v^12*N^10*Y^0
def literalDenominator45 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^1+((-1 : ℤ) : K)*v^4*N^2*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^1+((2 : ℤ) : K)*v^8*N^6*Y^1+((2 : ℤ) : K)*v^10*N^6*Y^1+((-1 : ℤ) : K)*v^12*N^8*Y^1+((-1 : ℤ) : K)*v^14*N^10*Y^1+((-1 : ℤ) : K)*v^16*N^10*Y^1+((1 : ℤ) : K)*v^18*N^12*Y^1
def literalQuotientNumerator45 (v N Y : K) : K := ((1 : ℤ) : K)*v^2*N^2*Y^1+((-1 : ℤ) : K)*v^4*N^2*Y^1+((-1 : ℤ) : K)*v^4*N^4*Y^0+((1 : ℤ) : K)*v^4*N^4*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^0+((-1 : ℤ) : K)*v^6*N^6*Y^0+((-1 : ℤ) : K)*v^8*N^6*Y^1+((1 : ℤ) : K)*v^10*N^8*Y^0
def literalNumerator46 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^2+((1 : ℤ) : K)*v^2*N^0*Y^2+((2 : ℤ) : K)*v^2*N^2*Y^1+((-2 : ℤ) : K)*v^4*N^2*Y^1+((-1 : ℤ) : K)*v^4*N^4*Y^0+((1 : ℤ) : K)*v^6*N^4*Y^0
def literalDenominator46 (v N Y : K) : K := ((-1 : ℤ) : K)*v^2*N^0*Y^1+((2 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^6*N^2*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^1+((-2 : ℤ) : K)*v^8*N^4*Y^1+((1 : ℤ) : K)*v^10*N^6*Y^1
def literalQuotientNumerator46 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((1 : ℤ) : K)*v^2*N^0*Y^1+((1 : ℤ) : K)*v^2*N^2*Y^0+((-1 : ℤ) : K)*v^4*N^2*Y^0
def literalNumerator47 (v N Y : K) : K := ((1 : ℤ) : K)*v^4*N^4*Y^2+((-1 : ℤ) : K)*v^4*N^6*Y^2+((-2 : ℤ) : K)*v^6*N^6*Y^1+((2 : ℤ) : K)*v^6*N^8*Y^1+((-1 : ℤ) : K)*v^8*N^6*Y^2+((1 : ℤ) : K)*v^8*N^8*Y^0+((1 : ℤ) : K)*v^8*N^8*Y^2+((-1 : ℤ) : K)*v^8*N^10*Y^0+((2 : ℤ) : K)*v^10*N^8*Y^1+((-2 : ℤ) : K)*v^10*N^10*Y^1+((-1 : ℤ) : K)*v^12*N^10*Y^0+((1 : ℤ) : K)*v^12*N^12*Y^0
def literalDenominator47 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-2 : ℤ) : K)*v^2*N^2*Y^1+((1 : ℤ) : K)*v^4*N^4*Y^1+((-2 : ℤ) : K)*v^6*N^4*Y^1+((4 : ℤ) : K)*v^8*N^6*Y^1+((-2 : ℤ) : K)*v^10*N^8*Y^1+((1 : ℤ) : K)*v^12*N^8*Y^1+((-2 : ℤ) : K)*v^14*N^10*Y^1+((1 : ℤ) : K)*v^16*N^12*Y^1
def literalQuotientNumerator47 (v N Y : K) : K := ((1 : ℤ) : K)*v^4*N^4*Y^1+((-1 : ℤ) : K)*v^4*N^6*Y^1+((-1 : ℤ) : K)*v^6*N^6*Y^0+((1 : ℤ) : K)*v^6*N^8*Y^0+((-1 : ℤ) : K)*v^8*N^6*Y^1+((1 : ℤ) : K)*v^8*N^8*Y^1+((1 : ℤ) : K)*v^10*N^8*Y^0+((-1 : ℤ) : K)*v^10*N^10*Y^0
def literalNumerator48 (v N Y : K) : K := ((-1 : ℤ) : K)*v^7*N^6*Y^2+((1 : ℤ) : K)*v^9*N^6*Y^2+((2 : ℤ) : K)*v^9*N^8*Y^1+((-2 : ℤ) : K)*v^11*N^8*Y^1+((-1 : ℤ) : K)*v^11*N^10*Y^0+((1 : ℤ) : K)*v^13*N^10*Y^0
def literalDenominator48 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^1+((-1 : ℤ) : K)*v^4*N^2*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^1+((2 : ℤ) : K)*v^8*N^6*Y^1+((2 : ℤ) : K)*v^10*N^6*Y^1+((-1 : ℤ) : K)*v^12*N^8*Y^1+((-1 : ℤ) : K)*v^14*N^10*Y^1+((-1 : ℤ) : K)*v^16*N^10*Y^1+((1 : ℤ) : K)*v^18*N^12*Y^1
def literalQuotientNumerator48 (v N Y : K) : K := ((-1 : ℤ) : K)*v^7*N^6*Y^1+((1 : ℤ) : K)*v^9*N^6*Y^1+((1 : ℤ) : K)*v^9*N^8*Y^0+((-1 : ℤ) : K)*v^11*N^8*Y^0
def literalNumerator69 (v N Y : K) : K := ((1 : ℤ) : K)*v^2*N^0*Y^1+((-1 : ℤ) : K)*v^4*N^2*Y^0
def literalDenominator69 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^0
def literalQuotientNumerator69 (v N Y : K) : K := ((1 : ℤ) : K)*v^2*N^0*Y^0
def literalNumerator70 (v N Y : K) : K := ((1 : ℤ) : K)*v^2*N^0*Y^2+((-2 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^0
def literalDenominator70 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^1+((1 : ℤ) : K)*v^8*N^6*Y^1
def literalQuotientNumerator70 (v N Y : K) : K := ((1 : ℤ) : K)*v^2*N^0*Y^1+((-1 : ℤ) : K)*v^4*N^2*Y^0
def literalNumerator85 (v N Y : K) : K := ((-1 : ℤ) : K)*v^2*N^2*Y^1+((1 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^4*N^4*Y^0+((-1 : ℤ) : K)*v^6*N^4*Y^0
def literalDenominator85 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^1+((-1 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^1
def literalQuotientNumerator85 (v N Y : K) : K := ((-1 : ℤ) : K)*v^2*N^2*Y^0+((1 : ℤ) : K)*v^4*N^2*Y^0
def literalNumerator86 (v N Y : K) : K := ((-1 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^0
def literalDenominator86 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((1 : ℤ) : K)*v^4*N^2*Y^1
def literalQuotientNumerator86 (v N Y : K) : K := ((-1 : ℤ) : K)*v^4*N^2*Y^0
def literalNumerator87 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^2*Y^1+((-1 : ℤ) : K)*v^2*N^4*Y^0
def literalDenominator87 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((1 : ℤ) : K)*v^2*N^2*Y^1
def literalQuotientNumerator87 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^2*Y^0
def literalNumerator88 (v N Y : K) : K := ((1 : ℤ) : K)*v^6*N^4*Y^2+((-1 : ℤ) : K)*v^6*N^6*Y^2+((-1 : ℤ) : K)*v^8*N^4*Y^2+((-2 : ℤ) : K)*v^8*N^6*Y^1+((2 : ℤ) : K)*v^8*N^8*Y^1+((2 : ℤ) : K)*v^10*N^6*Y^1+((1 : ℤ) : K)*v^10*N^6*Y^2+((1 : ℤ) : K)*v^10*N^8*Y^0+((1 : ℤ) : K)*v^10*N^8*Y^2+((-1 : ℤ) : K)*v^10*N^10*Y^0+((-1 : ℤ) : K)*v^12*N^8*Y^0+((-2 : ℤ) : K)*v^12*N^8*Y^1+((-1 : ℤ) : K)*v^12*N^8*Y^2+((-2 : ℤ) : K)*v^12*N^10*Y^1+((1 : ℤ) : K)*v^14*N^10*Y^0+((2 : ℤ) : K)*v^14*N^10*Y^1+((1 : ℤ) : K)*v^14*N^12*Y^0+((-1 : ℤ) : K)*v^16*N^12*Y^0
def literalDenominator88 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((3 : ℤ) : K)*v^2*N^2*Y^1+((1 : ℤ) : K)*v^4*N^2*Y^1+((-3 : ℤ) : K)*v^4*N^4*Y^1+((-2 : ℤ) : K)*v^6*N^4*Y^1+((1 : ℤ) : K)*v^6*N^6*Y^1+((-1 : ℤ) : K)*v^10*N^6*Y^1+((2 : ℤ) : K)*v^10*N^8*Y^1+((3 : ℤ) : K)*v^12*N^8*Y^1+((-1 : ℤ) : K)*v^12*N^10*Y^1+((-3 : ℤ) : K)*v^14*N^10*Y^1+((1 : ℤ) : K)*v^16*N^12*Y^1
def literalQuotientNumerator88 (v N Y : K) : K := ((1 : ℤ) : K)*v^6*N^4*Y^1+((-1 : ℤ) : K)*v^6*N^6*Y^1+((-1 : ℤ) : K)*v^8*N^4*Y^1+((-1 : ℤ) : K)*v^8*N^6*Y^0+((1 : ℤ) : K)*v^8*N^8*Y^0+((1 : ℤ) : K)*v^10*N^6*Y^0+((1 : ℤ) : K)*v^10*N^6*Y^1+((1 : ℤ) : K)*v^10*N^8*Y^1+((-1 : ℤ) : K)*v^12*N^8*Y^0+((-1 : ℤ) : K)*v^12*N^8*Y^1+((-1 : ℤ) : K)*v^12*N^10*Y^0+((1 : ℤ) : K)*v^14*N^10*Y^0
def literalNumerator89 (v N Y : K) : K := ((1 : ℤ) : K)*v^4*N^2*Y^2+((-2 : ℤ) : K)*v^6*N^4*Y^1+((1 : ℤ) : K)*v^8*N^6*Y^0
def literalDenominator89 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^1+((-1 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^1
def literalQuotientNumerator89 (v N Y : K) : K := ((1 : ℤ) : K)*v^4*N^2*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^0
def literalNumerator90 (v N Y : K) : K := ((-1 : ℤ) : K)*v^4*N^4*Y^2+((1 : ℤ) : K)*v^4*N^6*Y^2+((2 : ℤ) : K)*v^6*N^6*Y^1+((-2 : ℤ) : K)*v^6*N^8*Y^1+((1 : ℤ) : K)*v^8*N^6*Y^2+((-1 : ℤ) : K)*v^8*N^8*Y^0+((-1 : ℤ) : K)*v^8*N^8*Y^2+((1 : ℤ) : K)*v^8*N^10*Y^0+((-2 : ℤ) : K)*v^10*N^8*Y^1+((2 : ℤ) : K)*v^10*N^10*Y^1+((1 : ℤ) : K)*v^12*N^10*Y^0+((-1 : ℤ) : K)*v^12*N^12*Y^0
def literalDenominator90 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-3 : ℤ) : K)*v^2*N^2*Y^1+((3 : ℤ) : K)*v^4*N^4*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^1+((-1 : ℤ) : K)*v^6*N^6*Y^1+((3 : ℤ) : K)*v^8*N^6*Y^1+((-3 : ℤ) : K)*v^10*N^8*Y^1+((1 : ℤ) : K)*v^12*N^10*Y^1
def literalQuotientNumerator90 (v N Y : K) : K := ((-1 : ℤ) : K)*v^4*N^4*Y^1+((1 : ℤ) : K)*v^4*N^6*Y^1+((1 : ℤ) : K)*v^6*N^6*Y^0+((-1 : ℤ) : K)*v^6*N^8*Y^0+((1 : ℤ) : K)*v^8*N^6*Y^1+((-1 : ℤ) : K)*v^8*N^8*Y^1+((-1 : ℤ) : K)*v^10*N^8*Y^0+((1 : ℤ) : K)*v^10*N^10*Y^0
def literalNumerator91 (v N Y : K) : K := ((1 : ℤ) : K)*v^9*N^8*Y^2+((-2 : ℤ) : K)*v^11*N^8*Y^2+((-2 : ℤ) : K)*v^11*N^10*Y^1+((1 : ℤ) : K)*v^13*N^8*Y^2+((4 : ℤ) : K)*v^13*N^10*Y^1+((1 : ℤ) : K)*v^13*N^12*Y^0+((-2 : ℤ) : K)*v^15*N^10*Y^1+((-2 : ℤ) : K)*v^15*N^12*Y^0+((1 : ℤ) : K)*v^17*N^12*Y^0
def literalDenominator91 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((3 : ℤ) : K)*v^2*N^2*Y^1+((1 : ℤ) : K)*v^4*N^2*Y^1+((-3 : ℤ) : K)*v^4*N^4*Y^1+((-2 : ℤ) : K)*v^6*N^4*Y^1+((1 : ℤ) : K)*v^6*N^6*Y^1+((-1 : ℤ) : K)*v^10*N^6*Y^1+((2 : ℤ) : K)*v^10*N^8*Y^1+((3 : ℤ) : K)*v^12*N^8*Y^1+((-1 : ℤ) : K)*v^12*N^10*Y^1+((-3 : ℤ) : K)*v^14*N^10*Y^1+((1 : ℤ) : K)*v^16*N^12*Y^1
def literalQuotientNumerator91 (v N Y : K) : K := ((1 : ℤ) : K)*v^9*N^8*Y^1+((-2 : ℤ) : K)*v^11*N^8*Y^1+((-1 : ℤ) : K)*v^11*N^10*Y^0+((1 : ℤ) : K)*v^13*N^8*Y^1+((2 : ℤ) : K)*v^13*N^10*Y^0+((-1 : ℤ) : K)*v^15*N^10*Y^0
def literalNumerator102 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^0
def literalDenominator102 (v N Y : K) : K := ((-1 : ℤ) : K)*v^0*N^0*Y^1+((1 : ℤ) : K)*v^2*N^2*Y^1
def literalQuotientNumerator102 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^0
def literalNumerator103 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((1 : ℤ) : K)*v^2*N^0*Y^1+((-1 : ℤ) : K)*v^2*N^2*Y^0+((-1 : ℤ) : K)*v^4*N^2*Y^0+((-1 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^0
def literalDenominator103 (v N Y : K) : K := ((-1 : ℤ) : K)*v^2*N^0*Y^1+((1 : ℤ) : K)*v^4*N^2*Y^1
def literalQuotientNumerator103 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^0+((1 : ℤ) : K)*v^2*N^0*Y^0+((-1 : ℤ) : K)*v^4*N^2*Y^0
def literalNumerator104 (v N Y : K) : K := ((-1 : ℤ) : K)*v^4*N^2*Y^2+((1 : ℤ) : K)*v^4*N^4*Y^2+((2 : ℤ) : K)*v^6*N^4*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^2+((-2 : ℤ) : K)*v^6*N^6*Y^1+((-1 : ℤ) : K)*v^8*N^6*Y^0+((-2 : ℤ) : K)*v^8*N^6*Y^1+((-1 : ℤ) : K)*v^8*N^6*Y^2+((1 : ℤ) : K)*v^8*N^8*Y^0+((1 : ℤ) : K)*v^10*N^8*Y^0+((2 : ℤ) : K)*v^10*N^8*Y^1+((-1 : ℤ) : K)*v^12*N^10*Y^0
def literalDenominator104 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-3 : ℤ) : K)*v^2*N^2*Y^1+((3 : ℤ) : K)*v^4*N^4*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^1+((-1 : ℤ) : K)*v^6*N^6*Y^1+((3 : ℤ) : K)*v^8*N^6*Y^1+((-3 : ℤ) : K)*v^10*N^8*Y^1+((1 : ℤ) : K)*v^12*N^10*Y^1
def literalQuotientNumerator104 (v N Y : K) : K := ((-1 : ℤ) : K)*v^4*N^2*Y^1+((1 : ℤ) : K)*v^4*N^4*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^0+((1 : ℤ) : K)*v^6*N^4*Y^1+((-1 : ℤ) : K)*v^6*N^6*Y^0+((-1 : ℤ) : K)*v^8*N^6*Y^0+((-1 : ℤ) : K)*v^8*N^6*Y^1+((1 : ℤ) : K)*v^10*N^8*Y^0
def literalNumerator105 (v N Y : K) : K := ((-1 : ℤ) : K)*v^2*N^2*Y^2+((1 : ℤ) : K)*v^2*N^4*Y^2+((2 : ℤ) : K)*v^4*N^4*Y^1+((1 : ℤ) : K)*v^4*N^4*Y^2+((-2 : ℤ) : K)*v^4*N^6*Y^1+((1 : ℤ) : K)*v^6*N^4*Y^2+((-1 : ℤ) : K)*v^6*N^6*Y^0+((-2 : ℤ) : K)*v^6*N^6*Y^1+((-2 : ℤ) : K)*v^6*N^6*Y^2+((1 : ℤ) : K)*v^6*N^8*Y^0+((-2 : ℤ) : K)*v^8*N^6*Y^1+((-1 : ℤ) : K)*v^8*N^6*Y^2+((1 : ℤ) : K)*v^8*N^8*Y^0+((4 : ℤ) : K)*v^8*N^8*Y^1+((1 : ℤ) : K)*v^10*N^8*Y^0+((2 : ℤ) : K)*v^10*N^8*Y^1+((1 : ℤ) : K)*v^10*N^8*Y^2+((-2 : ℤ) : K)*v^10*N^10*Y^0+((-1 : ℤ) : K)*v^12*N^10*Y^0+((-2 : ℤ) : K)*v^12*N^10*Y^1+((1 : ℤ) : K)*v^14*N^12*Y^0
def literalDenominator105 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-3 : ℤ) : K)*v^2*N^2*Y^1+((3 : ℤ) : K)*v^4*N^4*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^1+((-1 : ℤ) : K)*v^6*N^6*Y^1+((3 : ℤ) : K)*v^8*N^6*Y^1+((-3 : ℤ) : K)*v^10*N^8*Y^1+((1 : ℤ) : K)*v^12*N^10*Y^1
def literalQuotientNumerator105 (v N Y : K) : K := ((-1 : ℤ) : K)*v^2*N^2*Y^1+((1 : ℤ) : K)*v^2*N^4*Y^1+((1 : ℤ) : K)*v^4*N^4*Y^0+((1 : ℤ) : K)*v^4*N^4*Y^1+((-1 : ℤ) : K)*v^4*N^6*Y^0+((1 : ℤ) : K)*v^6*N^4*Y^1+((-1 : ℤ) : K)*v^6*N^6*Y^0+((-2 : ℤ) : K)*v^6*N^6*Y^1+((-1 : ℤ) : K)*v^8*N^6*Y^0+((-1 : ℤ) : K)*v^8*N^6*Y^1+((2 : ℤ) : K)*v^8*N^8*Y^0+((1 : ℤ) : K)*v^10*N^8*Y^0+((1 : ℤ) : K)*v^10*N^8*Y^1+((-1 : ℤ) : K)*v^12*N^10*Y^0
def literalNumerator106 (v N Y : K) : K := ((-1 : ℤ) : K)*v^7*N^6*Y^2+((1 : ℤ) : K)*v^9*N^6*Y^2+((2 : ℤ) : K)*v^9*N^8*Y^1+((-2 : ℤ) : K)*v^11*N^8*Y^1+((-1 : ℤ) : K)*v^11*N^10*Y^0+((1 : ℤ) : K)*v^13*N^10*Y^0
def literalDenominator106 (v N Y : K) : K := ((1 : ℤ) : K)*v^0*N^0*Y^1+((-3 : ℤ) : K)*v^2*N^2*Y^1+((3 : ℤ) : K)*v^4*N^4*Y^1+((-1 : ℤ) : K)*v^6*N^4*Y^1+((-1 : ℤ) : K)*v^6*N^6*Y^1+((3 : ℤ) : K)*v^8*N^6*Y^1+((-3 : ℤ) : K)*v^10*N^8*Y^1+((1 : ℤ) : K)*v^12*N^10*Y^1
def literalQuotientNumerator106 (v N Y : K) : K := ((-1 : ℤ) : K)*v^7*N^6*Y^1+((1 : ℤ) : K)*v^9*N^6*Y^1+((1 : ℤ) : K)*v^9*N^8*Y^0+((-1 : ℤ) : K)*v^11*N^8*Y^0

def originalNumerator (v N Y : K) : Fin 34 → K := ![literalNumerator9 v N Y,literalNumerator10 v N Y,literalNumerator11 v N Y,literalNumerator12 v N Y,literalNumerator13 v N Y,literalNumerator14 v N Y,literalNumerator15 v N Y,literalNumerator16 v N Y,literalNumerator17 v N Y,literalNumerator38 v N Y,literalNumerator39 v N Y,literalNumerator40 v N Y,literalNumerator41 v N Y,literalNumerator42 v N Y,literalNumerator43 v N Y,literalNumerator44 v N Y,literalNumerator45 v N Y,literalNumerator46 v N Y,literalNumerator47 v N Y,literalNumerator48 v N Y,literalNumerator69 v N Y,literalNumerator70 v N Y,literalNumerator85 v N Y,literalNumerator86 v N Y,literalNumerator87 v N Y,literalNumerator88 v N Y,literalNumerator89 v N Y,literalNumerator90 v N Y,literalNumerator91 v N Y,literalNumerator102 v N Y,literalNumerator103 v N Y,literalNumerator104 v N Y,literalNumerator105 v N Y,literalNumerator106 v N Y]
def originalDenominator (v N Y : K) : Fin 34 → K := ![literalDenominator9 v N Y,literalDenominator10 v N Y,literalDenominator11 v N Y,literalDenominator12 v N Y,literalDenominator13 v N Y,literalDenominator14 v N Y,literalDenominator15 v N Y,literalDenominator16 v N Y,literalDenominator17 v N Y,literalDenominator38 v N Y,literalDenominator39 v N Y,literalDenominator40 v N Y,literalDenominator41 v N Y,literalDenominator42 v N Y,literalDenominator43 v N Y,literalDenominator44 v N Y,literalDenominator45 v N Y,literalDenominator46 v N Y,literalDenominator47 v N Y,literalDenominator48 v N Y,literalDenominator69 v N Y,literalDenominator70 v N Y,literalDenominator85 v N Y,literalDenominator86 v N Y,literalDenominator87 v N Y,literalDenominator88 v N Y,literalDenominator89 v N Y,literalDenominator90 v N Y,literalDenominator91 v N Y,literalDenominator102 v N Y,literalDenominator103 v N Y,literalDenominator104 v N Y,literalDenominator105 v N Y,literalDenominator106 v N Y]
def quotientNumerator (v N Y : K) : Fin 34 → K := ![literalQuotientNumerator9 v N Y,literalQuotientNumerator10 v N Y,literalQuotientNumerator11 v N Y,literalQuotientNumerator12 v N Y,literalQuotientNumerator13 v N Y,literalQuotientNumerator14 v N Y,literalQuotientNumerator15 v N Y,literalQuotientNumerator16 v N Y,literalQuotientNumerator17 v N Y,literalQuotientNumerator38 v N Y,literalQuotientNumerator39 v N Y,literalQuotientNumerator40 v N Y,literalQuotientNumerator41 v N Y,literalQuotientNumerator42 v N Y,literalQuotientNumerator43 v N Y,literalQuotientNumerator44 v N Y,literalQuotientNumerator45 v N Y,literalQuotientNumerator46 v N Y,literalQuotientNumerator47 v N Y,literalQuotientNumerator48 v N Y,literalQuotientNumerator69 v N Y,literalQuotientNumerator70 v N Y,literalQuotientNumerator85 v N Y,literalQuotientNumerator86 v N Y,literalQuotientNumerator87 v N Y,literalQuotientNumerator88 v N Y,literalQuotientNumerator89 v N Y,literalQuotientNumerator90 v N Y,literalQuotientNumerator91 v N Y,literalQuotientNumerator102 v N Y,literalQuotientNumerator103 v N Y,literalQuotientNumerator104 v N Y,literalQuotientNumerator105 v N Y,literalQuotientNumerator106 v N Y]
def originalValue (v N Y : K) (i : Fin 34) : K := originalNumerator v N Y i/originalDenominator v N Y i
def quotientValue (v N Y : K) (i : Fin 34) : K := quotientNumerator v N Y i/originalDenominator v N Y i

def originalRow (v N Y : K) : Fin 12 → Fin 44 → K := ![fun c => (if c=(2 : Fin 44) then originalValue v N Y 0 else 0)+(if c=(6 : Fin 44) then originalValue v N Y 1 else 0)+(if c=(10 : Fin 44) then originalValue v N Y 2 else 0)+(if c=(14 : Fin 44) then originalValue v N Y 3 else 0)+(if c=(18 : Fin 44) then originalValue v N Y 4 else 0)+(if c=(22 : Fin 44) then originalValue v N Y 1 else 0)+(if c=(26 : Fin 44) then originalValue v N Y 5 else 0)+(if c=(30 : Fin 44) then originalValue v N Y 6 else 0)+(if c=(34 : Fin 44) then originalValue v N Y 3 else 0)+(if c=(38 : Fin 44) then originalValue v N Y 7 else 0)+(if c=(42 : Fin 44) then originalValue v N Y 8 else 0),fun c => (if c=(3 : Fin 44) then originalValue v N Y 0 else 0)+(if c=(7 : Fin 44) then originalValue v N Y 1 else 0)+(if c=(11 : Fin 44) then originalValue v N Y 2 else 0)+(if c=(15 : Fin 44) then originalValue v N Y 3 else 0)+(if c=(19 : Fin 44) then originalValue v N Y 4 else 0)+(if c=(23 : Fin 44) then originalValue v N Y 1 else 0)+(if c=(27 : Fin 44) then originalValue v N Y 5 else 0)+(if c=(31 : Fin 44) then originalValue v N Y 6 else 0)+(if c=(35 : Fin 44) then originalValue v N Y 3 else 0)+(if c=(39 : Fin 44) then originalValue v N Y 7 else 0)+(if c=(43 : Fin 44) then originalValue v N Y 8 else 0),fun c => (if c=(2 : Fin 44) then originalValue v N Y 9 else 0)+(if c=(6 : Fin 44) then originalValue v N Y 10 else 0)+(if c=(10 : Fin 44) then originalValue v N Y 11 else 0)+(if c=(14 : Fin 44) then originalValue v N Y 12 else 0)+(if c=(18 : Fin 44) then originalValue v N Y 13 else 0)+(if c=(22 : Fin 44) then originalValue v N Y 14 else 0)+(if c=(26 : Fin 44) then originalValue v N Y 15 else 0)+(if c=(30 : Fin 44) then originalValue v N Y 16 else 0)+(if c=(34 : Fin 44) then originalValue v N Y 17 else 0)+(if c=(38 : Fin 44) then originalValue v N Y 18 else 0)+(if c=(42 : Fin 44) then originalValue v N Y 19 else 0),fun c => (if c=(3 : Fin 44) then originalValue v N Y 9 else 0)+(if c=(7 : Fin 44) then originalValue v N Y 10 else 0)+(if c=(11 : Fin 44) then originalValue v N Y 11 else 0)+(if c=(15 : Fin 44) then originalValue v N Y 12 else 0)+(if c=(19 : Fin 44) then originalValue v N Y 13 else 0)+(if c=(23 : Fin 44) then originalValue v N Y 14 else 0)+(if c=(27 : Fin 44) then originalValue v N Y 15 else 0)+(if c=(31 : Fin 44) then originalValue v N Y 16 else 0)+(if c=(35 : Fin 44) then originalValue v N Y 17 else 0)+(if c=(39 : Fin 44) then originalValue v N Y 18 else 0)+(if c=(43 : Fin 44) then originalValue v N Y 19 else 0),fun c => (if c=(12 : Fin 44) then originalValue v N Y 20 else 0)+(if c=(14 : Fin 44) then originalValue v N Y 21 else 0),fun c => (if c=(13 : Fin 44) then originalValue v N Y 20 else 0)+(if c=(15 : Fin 44) then originalValue v N Y 21 else 0),fun c => (if c=(18 : Fin 44) then originalValue v N Y 22 else 0)+(if c=(22 : Fin 44) then originalValue v N Y 23 else 0)+(if c=(26 : Fin 44) then originalValue v N Y 24 else 0)+(if c=(30 : Fin 44) then originalValue v N Y 25 else 0)+(if c=(34 : Fin 44) then originalValue v N Y 26 else 0)+(if c=(38 : Fin 44) then originalValue v N Y 27 else 0)+(if c=(42 : Fin 44) then originalValue v N Y 28 else 0),fun c => (if c=(19 : Fin 44) then originalValue v N Y 22 else 0)+(if c=(23 : Fin 44) then originalValue v N Y 23 else 0)+(if c=(27 : Fin 44) then originalValue v N Y 24 else 0)+(if c=(31 : Fin 44) then originalValue v N Y 25 else 0)+(if c=(35 : Fin 44) then originalValue v N Y 26 else 0)+(if c=(39 : Fin 44) then originalValue v N Y 27 else 0)+(if c=(43 : Fin 44) then originalValue v N Y 28 else 0),fun c => (if c=(18 : Fin 44) then originalValue v N Y 29 else 0)+(if c=(26 : Fin 44) then originalValue v N Y 30 else 0)+(if c=(30 : Fin 44) then originalValue v N Y 31 else 0)+(if c=(38 : Fin 44) then originalValue v N Y 32 else 0)+(if c=(42 : Fin 44) then originalValue v N Y 33 else 0),fun c => (if c=(19 : Fin 44) then originalValue v N Y 29 else 0)+(if c=(27 : Fin 44) then originalValue v N Y 30 else 0)+(if c=(31 : Fin 44) then originalValue v N Y 31 else 0)+(if c=(39 : Fin 44) then originalValue v N Y 32 else 0)+(if c=(43 : Fin 44) then originalValue v N Y 33 else 0),fun c => (if c=(32 : Fin 44) then originalValue v N Y 20 else 0)+(if c=(34 : Fin 44) then originalValue v N Y 21 else 0),fun c => (if c=(33 : Fin 44) then originalValue v N Y 20 else 0)+(if c=(35 : Fin 44) then originalValue v N Y 21 else 0)]
def quotientRow (v N Y : K) : Fin 12 → Fin 44 → K := ![fun c => (if c=(2 : Fin 44) then quotientValue v N Y 0 else 0)+(if c=(6 : Fin 44) then quotientValue v N Y 1 else 0)+(if c=(10 : Fin 44) then quotientValue v N Y 2 else 0)+(if c=(14 : Fin 44) then quotientValue v N Y 3 else 0)+(if c=(18 : Fin 44) then quotientValue v N Y 4 else 0)+(if c=(22 : Fin 44) then quotientValue v N Y 1 else 0)+(if c=(26 : Fin 44) then quotientValue v N Y 5 else 0)+(if c=(30 : Fin 44) then quotientValue v N Y 6 else 0)+(if c=(34 : Fin 44) then quotientValue v N Y 3 else 0)+(if c=(38 : Fin 44) then quotientValue v N Y 7 else 0)+(if c=(42 : Fin 44) then quotientValue v N Y 8 else 0),fun c => (if c=(3 : Fin 44) then quotientValue v N Y 0 else 0)+(if c=(7 : Fin 44) then quotientValue v N Y 1 else 0)+(if c=(11 : Fin 44) then quotientValue v N Y 2 else 0)+(if c=(15 : Fin 44) then quotientValue v N Y 3 else 0)+(if c=(19 : Fin 44) then quotientValue v N Y 4 else 0)+(if c=(23 : Fin 44) then quotientValue v N Y 1 else 0)+(if c=(27 : Fin 44) then quotientValue v N Y 5 else 0)+(if c=(31 : Fin 44) then quotientValue v N Y 6 else 0)+(if c=(35 : Fin 44) then quotientValue v N Y 3 else 0)+(if c=(39 : Fin 44) then quotientValue v N Y 7 else 0)+(if c=(43 : Fin 44) then quotientValue v N Y 8 else 0),fun c => (if c=(2 : Fin 44) then quotientValue v N Y 9 else 0)+(if c=(6 : Fin 44) then quotientValue v N Y 10 else 0)+(if c=(10 : Fin 44) then quotientValue v N Y 11 else 0)+(if c=(14 : Fin 44) then quotientValue v N Y 12 else 0)+(if c=(18 : Fin 44) then quotientValue v N Y 13 else 0)+(if c=(22 : Fin 44) then quotientValue v N Y 14 else 0)+(if c=(26 : Fin 44) then quotientValue v N Y 15 else 0)+(if c=(30 : Fin 44) then quotientValue v N Y 16 else 0)+(if c=(34 : Fin 44) then quotientValue v N Y 17 else 0)+(if c=(38 : Fin 44) then quotientValue v N Y 18 else 0)+(if c=(42 : Fin 44) then quotientValue v N Y 19 else 0),fun c => (if c=(3 : Fin 44) then quotientValue v N Y 9 else 0)+(if c=(7 : Fin 44) then quotientValue v N Y 10 else 0)+(if c=(11 : Fin 44) then quotientValue v N Y 11 else 0)+(if c=(15 : Fin 44) then quotientValue v N Y 12 else 0)+(if c=(19 : Fin 44) then quotientValue v N Y 13 else 0)+(if c=(23 : Fin 44) then quotientValue v N Y 14 else 0)+(if c=(27 : Fin 44) then quotientValue v N Y 15 else 0)+(if c=(31 : Fin 44) then quotientValue v N Y 16 else 0)+(if c=(35 : Fin 44) then quotientValue v N Y 17 else 0)+(if c=(39 : Fin 44) then quotientValue v N Y 18 else 0)+(if c=(43 : Fin 44) then quotientValue v N Y 19 else 0),fun c => (if c=(12 : Fin 44) then quotientValue v N Y 20 else 0)+(if c=(14 : Fin 44) then quotientValue v N Y 21 else 0),fun c => (if c=(13 : Fin 44) then quotientValue v N Y 20 else 0)+(if c=(15 : Fin 44) then quotientValue v N Y 21 else 0),fun c => (if c=(18 : Fin 44) then quotientValue v N Y 22 else 0)+(if c=(22 : Fin 44) then quotientValue v N Y 23 else 0)+(if c=(26 : Fin 44) then quotientValue v N Y 24 else 0)+(if c=(30 : Fin 44) then quotientValue v N Y 25 else 0)+(if c=(34 : Fin 44) then quotientValue v N Y 26 else 0)+(if c=(38 : Fin 44) then quotientValue v N Y 27 else 0)+(if c=(42 : Fin 44) then quotientValue v N Y 28 else 0),fun c => (if c=(19 : Fin 44) then quotientValue v N Y 22 else 0)+(if c=(23 : Fin 44) then quotientValue v N Y 23 else 0)+(if c=(27 : Fin 44) then quotientValue v N Y 24 else 0)+(if c=(31 : Fin 44) then quotientValue v N Y 25 else 0)+(if c=(35 : Fin 44) then quotientValue v N Y 26 else 0)+(if c=(39 : Fin 44) then quotientValue v N Y 27 else 0)+(if c=(43 : Fin 44) then quotientValue v N Y 28 else 0),fun c => (if c=(18 : Fin 44) then quotientValue v N Y 29 else 0)+(if c=(26 : Fin 44) then quotientValue v N Y 30 else 0)+(if c=(30 : Fin 44) then quotientValue v N Y 31 else 0)+(if c=(38 : Fin 44) then quotientValue v N Y 32 else 0)+(if c=(42 : Fin 44) then quotientValue v N Y 33 else 0),fun c => (if c=(19 : Fin 44) then quotientValue v N Y 29 else 0)+(if c=(27 : Fin 44) then quotientValue v N Y 30 else 0)+(if c=(31 : Fin 44) then quotientValue v N Y 31 else 0)+(if c=(39 : Fin 44) then quotientValue v N Y 32 else 0)+(if c=(43 : Fin 44) then quotientValue v N Y 33 else 0),fun c => (if c=(32 : Fin 44) then quotientValue v N Y 20 else 0)+(if c=(34 : Fin 44) then quotientValue v N Y 21 else 0),fun c => (if c=(33 : Fin 44) then quotientValue v N Y 20 else 0)+(if c=(35 : Fin 44) then quotientValue v N Y 21 else 0)]

theorem original_numerator_factor (v N Y : K) (i : Fin 34) :
    originalNumerator v N Y i=(Y-v^2*N^2)*quotientNumerator v N Y i := by
  fin_cases i <;> simp [originalNumerator,quotientNumerator,literalNumerator9,literalQuotientNumerator9,literalNumerator10,literalQuotientNumerator10,literalNumerator11,literalQuotientNumerator11,literalNumerator12,literalQuotientNumerator12,literalNumerator13,literalQuotientNumerator13,literalNumerator14,literalQuotientNumerator14,literalNumerator15,literalQuotientNumerator15,literalNumerator16,literalQuotientNumerator16,literalNumerator17,literalQuotientNumerator17,literalNumerator38,literalQuotientNumerator38,literalNumerator39,literalQuotientNumerator39,literalNumerator40,literalQuotientNumerator40,literalNumerator41,literalQuotientNumerator41,literalNumerator42,literalQuotientNumerator42,literalNumerator43,literalQuotientNumerator43,literalNumerator44,literalQuotientNumerator44,literalNumerator45,literalQuotientNumerator45,literalNumerator46,literalQuotientNumerator46,literalNumerator47,literalQuotientNumerator47,literalNumerator48,literalQuotientNumerator48,literalNumerator69,literalQuotientNumerator69,literalNumerator70,literalQuotientNumerator70,literalNumerator85,literalQuotientNumerator85,literalNumerator86,literalQuotientNumerator86,literalNumerator87,literalQuotientNumerator87,literalNumerator88,literalQuotientNumerator88,literalNumerator89,literalQuotientNumerator89,literalNumerator90,literalQuotientNumerator90,literalNumerator91,literalQuotientNumerator91,literalNumerator102,literalQuotientNumerator102,literalNumerator103,literalQuotientNumerator103,literalNumerator104,literalQuotientNumerator104,literalNumerator105,literalQuotientNumerator105,literalNumerator106,literalQuotientNumerator106] <;> ring

theorem original_value_factor (v N Y : K) (i : Fin 34) :
    originalValue v N Y i=(Y-v^2*N^2)*quotientValue v N Y i := by
  unfold originalValue quotientValue
  rw [original_numerator_factor,mul_div_assoc]

theorem original_row_factor (v N Y : K) (r : Fin 12) (c : Fin 44) :
    originalRow v N Y r c=(Y-v^2*N^2)*quotientRow v N Y r c := by
  fin_cases r <;> simp [originalRow,quotientRow,original_value_factor,mul_add,mul_ite]

def futureZeroFraction : Fin 19 → Fin 34 := ![2,3,6,7,8,11,12,16,17,18,19,21,25,26,27,28,31,32,33]

theorem future_zero_value (v N : K) (i : Fin 19) :
    quotientValue v N (v^2*N^2) (futureZeroFraction i)=0 := by
  have hz : quotientNumerator v N (v^2*N^2) (futureZeroFraction i)=0 := by
    fin_cases i <;> simp [futureZeroFraction,quotientNumerator,literalQuotientNumerator11,literalQuotientNumerator12,literalQuotientNumerator15,literalQuotientNumerator16,literalQuotientNumerator17,literalQuotientNumerator40,literalQuotientNumerator41,literalQuotientNumerator45,literalQuotientNumerator46,literalQuotientNumerator47,literalQuotientNumerator48,literalQuotientNumerator70,literalQuotientNumerator88,literalQuotientNumerator89,literalQuotientNumerator90,literalQuotientNumerator91,literalQuotientNumerator104,literalQuotientNumerator105,literalQuotientNumerator106] <;> ring
  unfold quotientValue
  rw [hz,zero_div]

def actualPrimitive (v : K) (n k2 k3 : ℕ) (r : Fin 12) : K :=
  dotProduct (originalRow v (v^n) ((v^k2)^2) r)
    (ThirdEndpointSource811.serializedSource44 v n k2 k3)

def regularizedPrimitive (v : K) (n k2 k3 : ℕ) (r : Fin 12) : K :=
  dotProduct (quotientRow v (v^n) ((v^k2)^2) r)
    (regularizedSource44 v n k2 k3)

theorem actual_primitive_in_box (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k2 ≤ n) (r : Fin 12) :
    actualPrimitive v n k2 k3 r=regularizedPrimitive v n k2 k3 r := by
  unfold actualPrimitive regularizedPrimitive dotProduct
  apply Finset.sum_congr rfl
  intro c _
  rw [original_row_factor]
  calc
    _ = quotientRow v (v^n) ((v^k2)^2) r c*
      (((v^k2)^2-v^2*(v^n)^2)*ThirdEndpointSource811.serializedSource44 v n k2 k3 c) := by ring
    _ = _ := by rw [actual_regularized_source v n k2 k3 hk c]

theorem actual_regularized_future_zero (v : K) (n k3 : ℕ) (r : Fin 12) :
    regularizedPrimitive v n (n+1) k3 r=0 := by
  have hz11 : quotientValue v (v^n) (v^2*(v^n)^2) 2=0 := future_zero_value v (v^n) 0
  have hz12 : quotientValue v (v^n) (v^2*(v^n)^2) 3=0 := future_zero_value v (v^n) 1
  have hz15 : quotientValue v (v^n) (v^2*(v^n)^2) 6=0 := future_zero_value v (v^n) 2
  have hz16 : quotientValue v (v^n) (v^2*(v^n)^2) 7=0 := future_zero_value v (v^n) 3
  have hz17 : quotientValue v (v^n) (v^2*(v^n)^2) 8=0 := future_zero_value v (v^n) 4
  have hz40 : quotientValue v (v^n) (v^2*(v^n)^2) 11=0 := future_zero_value v (v^n) 5
  have hz41 : quotientValue v (v^n) (v^2*(v^n)^2) 12=0 := future_zero_value v (v^n) 6
  have hz45 : quotientValue v (v^n) (v^2*(v^n)^2) 16=0 := future_zero_value v (v^n) 7
  have hz46 : quotientValue v (v^n) (v^2*(v^n)^2) 17=0 := future_zero_value v (v^n) 8
  have hz47 : quotientValue v (v^n) (v^2*(v^n)^2) 18=0 := future_zero_value v (v^n) 9
  have hz48 : quotientValue v (v^n) (v^2*(v^n)^2) 19=0 := future_zero_value v (v^n) 10
  have hz70 : quotientValue v (v^n) (v^2*(v^n)^2) 21=0 := future_zero_value v (v^n) 11
  have hz88 : quotientValue v (v^n) (v^2*(v^n)^2) 25=0 := future_zero_value v (v^n) 12
  have hz89 : quotientValue v (v^n) (v^2*(v^n)^2) 26=0 := future_zero_value v (v^n) 13
  have hz90 : quotientValue v (v^n) (v^2*(v^n)^2) 27=0 := future_zero_value v (v^n) 14
  have hz91 : quotientValue v (v^n) (v^2*(v^n)^2) 28=0 := future_zero_value v (v^n) 15
  have hz104 : quotientValue v (v^n) (v^2*(v^n)^2) 31=0 := future_zero_value v (v^n) 16
  have hz105 : quotientValue v (v^n) (v^2*(v^n)^2) 32=0 := future_zero_value v (v^n) 17
  have hz106 : quotientValue v (v^n) (v^2*(v^n)^2) 33=0 := future_zero_value v (v^n) 18
  have hs2 : regularizedSource44 v n (n+1) k3 2=0 := actual_regularized_future_closed v n k3 0
  have hs3 : regularizedSource44 v n (n+1) k3 3=0 := actual_regularized_future_closed v n k3 1
  have hs6 : regularizedSource44 v n (n+1) k3 6=0 := actual_regularized_future_closed v n k3 2
  have hs7 : regularizedSource44 v n (n+1) k3 7=0 := actual_regularized_future_closed v n k3 3
  have hs12 : regularizedSource44 v n (n+1) k3 12=0 := actual_regularized_future_closed v n k3 4
  have hs13 : regularizedSource44 v n (n+1) k3 13=0 := actual_regularized_future_closed v n k3 5
  have hs18 : regularizedSource44 v n (n+1) k3 18=0 := actual_regularized_future_closed v n k3 6
  have hs19 : regularizedSource44 v n (n+1) k3 19=0 := actual_regularized_future_closed v n k3 7
  have hs22 : regularizedSource44 v n (n+1) k3 22=0 := actual_regularized_future_closed v n k3 8
  have hs23 : regularizedSource44 v n (n+1) k3 23=0 := actual_regularized_future_closed v n k3 9
  have hs26 : regularizedSource44 v n (n+1) k3 26=0 := actual_regularized_future_closed v n k3 10
  have hs27 : regularizedSource44 v n (n+1) k3 27=0 := actual_regularized_future_closed v n k3 11
  have hs32 : regularizedSource44 v n (n+1) k3 32=0 := actual_regularized_future_closed v n k3 12
  have hs33 : regularizedSource44 v n (n+1) k3 33=0 := actual_regularized_future_closed v n k3 13
  have hp : (v^(n+1))^2=v^2*(v^n)^2 := by rw [pow_succ]; ring
  unfold regularizedPrimitive dotProduct
  rw [hp]
  fin_cases r
  all_goals simp [quotientRow,add_mul,Finset.sum_add_distrib,ite_mul,hz11,hz12,hz15,hz16,hz17,hz40,hz41,hz45,hz46,hz47,hz48,hz70,hz88,hz89,hz90,hz91,hz104,hz105,hz106,hs2,hs3,hs6,hs7,hs12,hs13,hs18,hs19,hs22,hs23,hs26,hs27,hs32,hs33,zero_mul,mul_zero,zero_add,add_zero]

#print axioms original_numerator_factor
#print axioms original_value_factor
#print axioms original_row_factor
#print axioms future_zero_value
#print axioms actual_primitive_in_box
#print axioms actual_regularized_future_zero
end
end JonesRec.Holonomic.LowerSymmetryFuturePrimitive811
