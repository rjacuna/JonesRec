import JonesRec.Ore.Check.K811.LeadingA0Source11Column13.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column13
open Polynomial JonesRec.Ore.Native
def value : ℚ := (89579638085229907822393714849917620757076264225258483777379299666943065892073223294100758712456594731994068963058348225693157282243648357671760419644252658459804801433600 : ℚ) / 1
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source11Column13.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source11Column13.Data.dl⁻¹) * (signedNatPoly [89579638085229907822393714849917620757076264225258483777379299666943065892073223294100758712456594731994068963058348225693157282243648357671760419644252658459804801433600] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source11Column13.Data.dl⁻¹ * ((89579638085229907822393714849917620757076264225258483777379299666943065892073223294100758712456594731994068963058348225693157282243648357671760419644252658459804801433600 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column13
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column13.actual_residue
