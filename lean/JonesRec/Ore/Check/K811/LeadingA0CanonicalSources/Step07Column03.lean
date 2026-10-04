import JonesRec.Ore.Check.K811.LeadingA0Source07Column03.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column03
open Polynomial JonesRec.Ore.Native
def value : ℚ := (103946292518659443016965891637020950078740175187410449616925856368758297709336869678511149116186180033060996541726438567913952209375 : ℚ) / 1237940039285380274899124224
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source07Column03.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source07Column03.Data.dl⁻¹) * (signedNatPoly [103946292518659443016965891637020950078740175187410449616925856368758297709336869678511149116186180033060996541726438567913952209375] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source07Column03.Data.dl⁻¹ * ((103946292518659443016965891637020950078740175187410449616925856368758297709336869678511149116186180033060996541726438567913952209375 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column03
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column03.actual_residue
