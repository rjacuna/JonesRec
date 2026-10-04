import JonesRec.Ore.Check.K811.LeadingA0Source04Column02.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column02
open Polynomial JonesRec.Ore.Native
def value : ℚ := (118459965733910133784985396761312665613404426881883441704264241211138265375018257560016415172057170005698345027841875 : ℚ) / 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924672
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source04Column02.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source04Column02.Data.dl⁻¹) * (signedNatPoly [118459965733910133784985396761312665613404426881883441704264241211138265375018257560016415172057170005698345027841875] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source04Column02.Data.dl⁻¹ * ((118459965733910133784985396761312665613404426881883441704264241211138265375018257560016415172057170005698345027841875 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column02
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column02.actual_residue
