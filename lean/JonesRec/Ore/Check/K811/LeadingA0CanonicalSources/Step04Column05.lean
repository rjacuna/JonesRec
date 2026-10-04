import JonesRec.Ore.Check.K811.LeadingA0Source04Column05.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column05
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-94450207105602132104921941734838763951248137067427674273860947833337372227183716788372812392027906372400716533378681270928932625 : ℚ) / 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source04Column05.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source04Column05.Data.dl⁻¹) * (signedNatPoly [0] [94450207105602132104921941734838763951248137067427674273860947833337372227183716788372812392027906372400716533378681270928932625]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source04Column05.Data.dl⁻¹ * ((0 : ℚ) - (94450207105602132104921941734838763951248137067427674273860947833337372227183716788372812392027906372400716533378681270928932625 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column05
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column05.actual_residue
