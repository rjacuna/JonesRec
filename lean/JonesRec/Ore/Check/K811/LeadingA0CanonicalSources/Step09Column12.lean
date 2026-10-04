import JonesRec.Ore.Check.K811.LeadingA0Source09Column12.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column12
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-3578861127104033711527016984502412371198719526597182833375510508691838242581104972178194079589957661848703854238875043319104143360 : ℚ) / 1
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source09Column12.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source09Column12.Data.dl⁻¹) * (signedNatPoly [0] [3578861127104033711527016984502412371198719526597182833375510508691838242581104972178194079589957661848703854238875043319104143360]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source09Column12.Data.dl⁻¹ * ((0 : ℚ) - (3578861127104033711527016984502412371198719526597182833375510508691838242581104972178194079589957661848703854238875043319104143360 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column12
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column12.actual_residue
