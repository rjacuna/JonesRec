import JonesRec.Ore.Check.K811.LeadingA0Source08Column12.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column12
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-2014738914095286037286664536944418418657535764991915683568514808308798099118361809901662776643110264590230525 : ℚ) / 131072
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source08Column12.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source08Column12.Data.dl⁻¹) * (signedNatPoly [0] [2014738914095286037286664536944418418657535764991915683568514808308798099118361809901662776643110264590230525]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source08Column12.Data.dl⁻¹ * ((0 : ℚ) - (2014738914095286037286664536944418418657535764991915683568514808308798099118361809901662776643110264590230525 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column12
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column12.actual_residue
