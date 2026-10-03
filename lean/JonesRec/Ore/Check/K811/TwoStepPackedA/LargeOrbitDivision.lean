import JonesRec.Ore.Sys.TwoStepColumnBalances
import JonesRec.Ore.Sys.CertBridge
import JonesRec.Ore.Check.K811.TwoStepPackedA.Balance00Division
import JonesRec.Ore.Check.K811.TwoStepPackedA.Balance01Division
import JonesRec.Ore.Check.K811.TwoStepPackedA.Balance02Division
import JonesRec.Ore.Check.K811.TwoStepPackedA.Balance03Division
import JonesRec.Ore.Check.K811.TwoStepPackedA.Balance04Division
import JonesRec.Ore.Check.K811.TwoStepPackedA.Balance05Division
import JonesRec.Ore.Check.K811.TwoStepPackedA.Balance06Division
import JonesRec.Ore.Check.K811.TwoStepPackedA.Balance07Division
import JonesRec.Ore.Check.K811.TwoStepPackedA.Balance08Division
import JonesRec.Ore.Check.K811.TwoStepPackedA.Balance09Division
import JonesRec.Ore.Check.K811.TwoStepPackedA.Balance10Division
import JonesRec.Ore.Check.K811.TwoStepPackedA.Balance11Division
import JonesRec.Ore.Check.K811.TwoStepPackedA.Balance12Division

/-! Exact quotient assembly for the actual degree82 A orbit.
The conclusion is algebraic companion coverage; no sequence or Ann premise. -/
namespace JonesRec.Ore.Check.K811.TwoStepPackedA.LargeOrbitDivision
open Polynomial JonesRec.Ore.Sys JonesRec.Ore.DCurv
open LeadingDivision

theorem actual_two_step_division :
    ∀ i j, divisor ∣ Phi0 rb 13 (2 : ℚ) 2 i j := by
  apply dvd_Phi0_two_of_explicit_balances rb 12 (2 : ℚ) divisor
    LeadingDivision.actual_leading_division
  intro i
  fin_cases i
  · simpa using Balance00Division.actual_balance0_division
  · simpa using Balance01Division.actual_balance1_division
  · simpa using Balance02Division.actual_balance2_division
  · simpa using Balance03Division.actual_balance3_division
  · simpa using Balance04Division.actual_balance4_division
  · simpa using Balance05Division.actual_balance5_division
  · simpa using Balance06Division.actual_balance6_division
  · simpa using Balance07Division.actual_balance7_division
  · simpa using Balance08Division.actual_balance8_division
  · simpa using Balance09Division.actual_balance9_division
  · simpa using Balance10Division.actual_balance10_division
  · simpa using Balance11Division.actual_balance11_division
  · simpa using Balance12Division.actual_balance12_division

/-- The record index remains the actual saved orbit bank, including its window. -/
abbrev orbitIndex : Fin K811N.orbsA.length := ⟨3, by decide +kernel⟩

theorem orbit_a : aOf K811N.orbsA orbitIndex = -8 := by decide +kernel
theorem orbit_w : wOf K811N.orbsA orbitIndex = 2 := by decide +kernel
theorem orbit_multiplicity :
    (∑ t ∈ Finset.range (wOf K811N.orbsA orbitIndex),
      onOf K811N.orbsA orbitIndex t) = 1 := by decide +kernel
theorem orbit_can : canOf K811N.orbsA orbitIndex = polyQ OrbitBinding.can := by rfl

theorem actual_orbit_window_division : ∀ i j,
    ptPoly (2 : ℚ) (canOf K811N.orbsA orbitIndex) (aOf K811N.orbsA orbitIndex) ^
      (∑ t ∈ Finset.range (wOf K811N.orbsA orbitIndex),
        onOf K811N.orbsA orbitIndex t) ∣
    Phi0 rb 13 (2 : ℚ) (wOf K811N.orbsA orbitIndex) i j := by
  intro i j
  rw [orbit_multiplicity, orbit_w, orbit_a, orbit_can, pow_one]
  exact actual_two_step_division i j

end JonesRec.Ore.Check.K811.TwoStepPackedA.LargeOrbitDivision
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.LargeOrbitDivision.actual_two_step_division

#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.LargeOrbitDivision.actual_orbit_window_division
