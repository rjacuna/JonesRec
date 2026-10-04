import JonesRec.Ore.Check.K811.LeadingA0Source09Column05.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column05
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-163145095742973354346066043805409030240664875284734630508780294194419674408482500212782873142511444490469479170563221693201226220977739831732585217063921451073536000 : ℚ) / 1
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source09Column05.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source09Column05.Data.dl⁻¹) * (signedNatPoly [0] [163145095742973354346066043805409030240664875284734630508780294194419674408482500212782873142511444490469479170563221693201226220977739831732585217063921451073536000]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source09Column05.Data.dl⁻¹ * ((0 : ℚ) - (163145095742973354346066043805409030240664875284734630508780294194419674408482500212782873142511444490469479170563221693201226220977739831732585217063921451073536000 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column05
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column05.actual_residue
