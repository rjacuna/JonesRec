import JonesRec.Ore.Check.K811.LeadingA0Source04Column07.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column07
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-101279780218151766795766257741268246512663485080269346732621967092027392742212955630463370599639001946598435066307084672460897380375 : ℚ) / 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source04Column07.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source04Column07.Data.dl⁻¹) * (signedNatPoly [0] [101279780218151766795766257741268246512663485080269346732621967092027392742212955630463370599639001946598435066307084672460897380375]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source04Column07.Data.dl⁻¹ * ((0 : ℚ) - (101279780218151766795766257741268246512663485080269346732621967092027392742212955630463370599639001946598435066307084672460897380375 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column07
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column07.actual_residue
