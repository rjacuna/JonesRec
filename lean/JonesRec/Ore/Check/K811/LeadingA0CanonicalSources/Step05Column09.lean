import JonesRec.Ore.Check.K811.LeadingA0Source05Column09.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column09
open Polynomial JonesRec.Ore.Native
def value : ℚ := (7188088836538743903228355294263046419999495262418926195713221678466680082188659387918047224128622266837465133337349143780466125 : ℚ) / 431359146674410236714672241392314090778194310760649159697657763987456
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source05Column09.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source05Column09.Data.dl⁻¹) * (signedNatPoly [7188088836538743903228355294263046419999495262418926195713221678466680082188659387918047224128622266837465133337349143780466125] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source05Column09.Data.dl⁻¹ * ((7188088836538743903228355294263046419999495262418926195713221678466680082188659387918047224128622266837465133337349143780466125 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column09
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column09.actual_residue
