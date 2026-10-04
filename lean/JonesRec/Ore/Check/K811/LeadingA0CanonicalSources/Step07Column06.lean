import JonesRec.Ore.Check.K811.LeadingA0Source07Column06.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column06
open Polynomial JonesRec.Ore.Native
def value : ℚ := (101279780218151766795766257741268246512663485080269346732621967092027392742212955630463370599639001946598435066307084672460897380375 : ℚ) / 309485009821345068724781056
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source07Column06.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source07Column06.Data.dl⁻¹) * (signedNatPoly [101279780218151766795766257741268246512663485080269346732621967092027392742212955630463370599639001946598435066307084672460897380375] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source07Column06.Data.dl⁻¹ * ((101279780218151766795766257741268246512663485080269346732621967092027392742212955630463370599639001946598435066307084672460897380375 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column06
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column06.actual_residue
