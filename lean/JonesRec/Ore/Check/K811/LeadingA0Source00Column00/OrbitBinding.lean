import JonesRec.Ore.Check.K811.LeadingA0Source00Column00.QuotientBinding
import JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding

namespace JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys

theorem actual_point_binding : QuotientBinding.pi = ptPoly (2 : ℚ)
    (canOf K811N.orbsA IntegralA0.OrbitBinding.orbitIndex)
    (aOf K811N.orbsA IntegralA0.OrbitBinding.orbitIndex) := by
  rw [IntegralA0.OrbitBinding.orbit_can, IntegralA0.OrbitBinding.orbit_a]
  have hp : polyL (ptPolyL 2 IntegralA0.OrbitBinding.can (-13)) =
      ptPoly (2 : ℚ) (polyQ IntegralA0.OrbitBinding.can) (-13) := by
    rw [polyL_ptPolyL (by norm_num), pointPoly_eq_ptPoly 2 (by decide +kernel)]
    norm_num
  have hl : ptPolyL 2 IntegralA0.OrbitBinding.can (-13) =
      [(1 / 8192 : ℚ), 1] := by decide +kernel
  rw [hl] at hp
  rw [← hp]
  simp [QuotientBinding.pi, polyL]
  ring

theorem actual_source_holds_at_actual_point : LeadingResidue.Holds
    (ptPoly (2 : ℚ) (canOf K811N.orbsA IntegralA0.OrbitBinding.orbitIndex)
      (aOf K811N.orbsA IntegralA0.OrbitBinding.orbitIndex))
    1 QuotientBinding.actualSource QuotientBinding.quotient := by
  rw [← actual_point_binding]
  exact QuotientBinding.actual_source_holds

end JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_source_holds_at_actual_point
