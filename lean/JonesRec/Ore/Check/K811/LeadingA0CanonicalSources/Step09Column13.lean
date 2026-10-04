import JonesRec.Ore.Check.K811.LeadingA0Source09Column13.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column13
open Polynomial JonesRec.Ore.Native
def value : ℚ := (43717293096237992708548804197615719343234507417752873074658459855363040868447626643955323458220331503655583744000 : ℚ) / 1
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source09Column13.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source09Column13.Data.dl⁻¹) * (signedNatPoly [43717293096237992708548804197615719343234507417752873074658459855363040868447626643955323458220331503655583744000] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source09Column13.Data.dl⁻¹ * ((43717293096237992708548804197615719343234507417752873074658459855363040868447626643955323458220331503655583744000 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column13
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column13.actual_residue
