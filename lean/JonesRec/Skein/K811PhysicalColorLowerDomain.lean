import JonesRec.Skein.K811PhysicalColorLowerCoefficients
namespace JonesRec.Skein.K811PhysicalColorLowerDomain
open K811PhysicalColorLowerCoefficients K811PhysicalOffset1LiteralGuards
set_option maxHeartbeats 0
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
/-- Original F14 denominators include the genuine color-one factors v*N±1.
These follow from transcendence at every nonnegative color, including n=0. -/
theorem lower_regular_at (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    LowerRegular v (v^n) (v^(2*k3)) := by
  refine ⟨original_regular_at v hv n k3, ?_, ?_⟩
  · simpa [sub_eq_add_neg,add_comm] using
      Holonomic.ThirdSourceGuard811.monomial_add_ne v hv 1 1 0 (by decide) (-1) n k3
  · simpa [add_comm] using
      Holonomic.ThirdSourceGuard811.monomial_add_ne v hv 1 1 0 (by decide) (1) n k3
#print axioms lower_regular_at
end
end JonesRec.Skein.K811PhysicalColorLowerDomain
