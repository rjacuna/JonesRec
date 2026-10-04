import JonesRec.Ore.Check.K811.LeadingA0Source07Column11.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column11
open Polynomial JonesRec.Ore.Native
def value : ℚ := (118459965733910133784985396761312665613404426881883441704264241211138265375018257560016415172057170005698345027841875 : ℚ) / 2417851639229258349412352
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source07Column11.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source07Column11.Data.dl⁻¹) * (signedNatPoly [118459965733910133784985396761312665613404426881883441704264241211138265375018257560016415172057170005698345027841875] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source07Column11.Data.dl⁻¹ * ((118459965733910133784985396761312665613404426881883441704264241211138265375018257560016415172057170005698345027841875 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column11
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column11.actual_residue
