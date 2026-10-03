import JonesRec.Skein.K811PhysicalSecondLocal24Polynomial811
import JonesRec.Holonomic.PhysicalSecondLocalAtoms811

namespace JonesRec.Skein.K811PhysicalSecondLocal24Guards811
open JonesRec.Holonomic
open K811PhysicalSecondLocal24Data811 K811PhysicalSecondLocal24Polynomial811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K

/-- Literal leaf denominators and nested divisors are proved before reduction.
The actual finite top is retained in its separate regularized source theorem. -/
theorem original_regular_at (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2 < n) :
    OriginalRegular v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hp := PhysicalSecondLocalAtoms811.regular_at v hv n k2 k3 hk
  constructor

#print axioms original_regular_at
end JonesRec.Skein.K811PhysicalSecondLocal24Guards811
