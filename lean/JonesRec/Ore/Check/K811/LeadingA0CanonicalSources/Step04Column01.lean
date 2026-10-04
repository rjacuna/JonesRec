import JonesRec.Ore.Check.K811.LeadingA0Source04Column01.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column01
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-148531677779510790620026932793947074036961321548682601761687875982382929653592617360534170114419641775 : ℚ) / 31082702275611665134711390509176302506278509424834232340028998555822468563283335970816
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source04Column01.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source04Column01.Data.dl⁻¹) * (signedNatPoly [0] [148531677779510790620026932793947074036961321548682601761687875982382929653592617360534170114419641775]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source04Column01.Data.dl⁻¹ * ((0 : ℚ) - (148531677779510790620026932793947074036961321548682601761687875982382929653592617360534170114419641775 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column01
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column01.actual_residue
