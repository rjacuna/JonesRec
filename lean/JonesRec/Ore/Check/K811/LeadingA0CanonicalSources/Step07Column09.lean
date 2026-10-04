import JonesRec.Ore.Check.K811.LeadingA0Source07Column09.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column09
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-3696199121108393264188768528962868225334086169426726383832513827888278534805893170136419361730929296550765773888492335875 : ℚ) / 4835703278458516698824704
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source07Column09.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source07Column09.Data.dl⁻¹) * (signedNatPoly [0] [3696199121108393264188768528962868225334086169426726383832513827888278534805893170136419361730929296550765773888492335875]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source07Column09.Data.dl⁻¹ * ((0 : ℚ) - (3696199121108393264188768528962868225334086169426726383832513827888278534805893170136419361730929296550765773888492335875 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column09
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column09.actual_residue
