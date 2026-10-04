import JonesRec.Ore.Check.K811.LeadingA0Source01Column00.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step01Column00
open Polynomial JonesRec.Ore.Native
def value : ℚ := (4514867476310859481856509726432809880880610050545407308505945478056997061310092505036150644666121720920315401767152746275 : ℚ) / 126633165554229521438977290762059361297987250739820462036000284719563379254544315991201997343356439034674007770120263341747898897565056619503383631412169301973302667340133957632
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source01Column00.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source01Column00.Data.dl⁻¹) * (signedNatPoly [4514867476310859481856509726432809880880610050545407308505945478056997061310092505036150644666121720920315401767152746275] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source01Column00.Data.dl⁻¹ * ((4514867476310859481856509726432809880880610050545407308505945478056997061310092505036150644666121720920315401767152746275 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step01Column00
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step01Column00.actual_residue
