import JonesRec.Ore.Check.K811.LeadingA0Source02Column00.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step02Column00
open Polynomial JonesRec.Ore.Native
def value : ℚ := (39760646446882667722592308744074870758808635780726829647991016695744329689157554315857235868152503375 : ℚ) / 47634102635436893179040485073748265163400240214004076398607741693502376385799646303105256699577209032590132615988260237052123652332890095616
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source02Column00.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source02Column00.Data.dl⁻¹) * (signedNatPoly [39760646446882667722592308744074870758808635780726829647991016695744329689157554315857235868152503375] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source02Column00.Data.dl⁻¹ * ((39760646446882667722592308744074870758808635780726829647991016695744329689157554315857235868152503375 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step02Column00
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step02Column00.actual_residue
