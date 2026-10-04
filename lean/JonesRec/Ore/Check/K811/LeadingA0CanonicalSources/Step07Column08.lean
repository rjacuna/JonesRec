import JonesRec.Ore.Check.K811.LeadingA0Source07Column08.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column08
open Polynomial JonesRec.Ore.Native
def value : ℚ := (94450207105602132104921941734838763951248137067427674273860947833337372227183716788372812392027906372400716533378681270928932625 : ℚ) / 309485009821345068724781056
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source07Column08.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source07Column08.Data.dl⁻¹) * (signedNatPoly [94450207105602132104921941734838763951248137067427674273860947833337372227183716788372812392027906372400716533378681270928932625] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source07Column08.Data.dl⁻¹ * ((94450207105602132104921941734838763951248137067427674273860947833337372227183716788372812392027906372400716533378681270928932625 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column08
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column08.actual_residue
