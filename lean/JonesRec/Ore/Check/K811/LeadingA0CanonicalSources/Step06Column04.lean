import JonesRec.Ore.Check.K811.LeadingA0Source06Column04.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column04
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-7188088836538743903228355294263046419999495262418926195713221678466680082188659387918047224128622266837465133337349143780466125 : ℚ) / 91343852333181432387730302044767688728495783936
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source06Column04.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source06Column04.Data.dl⁻¹) * (signedNatPoly [0] [7188088836538743903228355294263046419999495262418926195713221678466680082188659387918047224128622266837465133337349143780466125]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source06Column04.Data.dl⁻¹ * ((0 : ℚ) - (7188088836538743903228355294263046419999495262418926195713221678466680082188659387918047224128622266837465133337349143780466125 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column04
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column04.actual_residue
