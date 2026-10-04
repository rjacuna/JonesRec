import JonesRec.Ore.Check.K811.LeadingA0Source09Column08.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column08
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-90281973205699656744399140618601653711777558002147144005392076037103121175606865393909202681019839810820214480958067261047683667688455078966574653258906754601592345330 : ℚ) / 1
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source09Column08.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source09Column08.Data.dl⁻¹) * (signedNatPoly [0] [90281973205699656744399140618601653711777558002147144005392076037103121175606865393909202681019839810820214480958067261047683667688455078966574653258906754601592345330]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source09Column08.Data.dl⁻¹ * ((0 : ℚ) - (90281973205699656744399140618601653711777558002147144005392076037103121175606865393909202681019839810820214480958067261047683667688455078966574653258906754601592345330 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column08
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column08.actual_residue
