import JonesRec.Holonomic.SavedUnitPhi0All811.C1Selected28.Actual
import JonesRec.Holonomic.SavedUnitPhi0Denominators811.D38
import JonesRec.Holonomic.SavedUnitPhi0Denominators811.D39
import JonesRec.Holonomic.SavedUnitPhi0Denominators811.D40
namespace JonesRec.Holonomic.SavedUnitPhi0Actual811.C1Selected28
open JonesRec.Holonomic.SavedUnitPhi0All811.C1Selected28.Actual
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
theorem actual_coefficient (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k<n) :
    originalNum v (v^n) ((v^k)^2) / originalDen v (v^n) ((v^k)^2) =
      leftNum v (v^n) ((v^k)^2) / leftDen v (v^n) ((v^k)^2) +
      rightNum v (v^n) ((v^k)^2) / rightDen v (v^n) ((v^k)^2) := by
  apply coefficient_binding
  · change JonesRec.Holonomic.SavedUnitPhi0Denominators811.D38.denominator v (v^n) ((v^k)^2) ≠ 0
    exact JonesRec.Holonomic.SavedUnitPhi0Denominators811.D38.actual_denominator_ne v hv n k hk
  · change JonesRec.Holonomic.SavedUnitPhi0Denominators811.D39.denominator v (v^n) ((v^k)^2) ≠ 0
    exact JonesRec.Holonomic.SavedUnitPhi0Denominators811.D39.actual_denominator_ne v hv n k hk
  · change JonesRec.Holonomic.SavedUnitPhi0Denominators811.D40.denominator v (v^n) ((v^k)^2) ≠ 0
    exact JonesRec.Holonomic.SavedUnitPhi0Denominators811.D40.actual_denominator_ne v hv n k hk
#print axioms actual_coefficient
end
end JonesRec.Holonomic.SavedUnitPhi0Actual811.C1Selected28
