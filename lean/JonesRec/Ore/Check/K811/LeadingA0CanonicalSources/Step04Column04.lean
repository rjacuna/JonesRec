import JonesRec.Ore.Check.K811.LeadingA0Source04Column04.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column04
open Polynomial JonesRec.Ore.Native
def value : ℚ := (3696199121108393264188768528962868225334086169426726383832513827888278534805893170136419361730929296550765773888492335875 : ℚ) / 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849344
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source04Column04.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source04Column04.Data.dl⁻¹) * (signedNatPoly [3696199121108393264188768528962868225334086169426726383832513827888278534805893170136419361730929296550765773888492335875] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source04Column04.Data.dl⁻¹ * ((3696199121108393264188768528962868225334086169426726383832513827888278534805893170136419361730929296550765773888492335875 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column04
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column04.actual_residue
