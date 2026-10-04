import JonesRec.Ore.Check.K811.LeadingA0Source09Column03.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column03
open Polynomial JonesRec.Ore.Native
def value : ℚ := (2728392386725376286516051240509057851026426226876717684116798645373536651021568580493639064605642492656814593939888347925987403258601892464399751379718023515496688857907200 : ℚ) / 1
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source09Column03.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source09Column03.Data.dl⁻¹) * (signedNatPoly [2728392386725376286516051240509057851026426226876717684116798645373536651021568580493639064605642492656814593939888347925987403258601892464399751379718023515496688857907200] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source09Column03.Data.dl⁻¹ * ((2728392386725376286516051240509057851026426226876717684116798645373536651021568580493639064605642492656814593939888347925987403258601892464399751379718023515496688857907200 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column03
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column03.actual_residue
