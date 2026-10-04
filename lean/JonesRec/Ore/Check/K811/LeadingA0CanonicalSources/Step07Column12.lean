import JonesRec.Ore.Check.K811.LeadingA0Source07Column12.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column12
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-148531677779510790620026932793947074036961321548682601761687875982382929653592617360534170114419641775 : ℚ) / 295147905179352825856
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source07Column12.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source07Column12.Data.dl⁻¹) * (signedNatPoly [0] [148531677779510790620026932793947074036961321548682601761687875982382929653592617360534170114419641775]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source07Column12.Data.dl⁻¹ * ((0 : ℚ) - (148531677779510790620026932793947074036961321548682601761687875982382929653592617360534170114419641775 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column12
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column12.actual_residue
