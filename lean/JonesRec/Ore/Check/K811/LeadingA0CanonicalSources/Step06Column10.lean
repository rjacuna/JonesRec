import JonesRec.Ore.Check.K811.LeadingA0Source06Column10.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column10
open Polynomial JonesRec.Ore.Native
def value : ℚ := (56955974055038758595700325076242105353819361624388863035685333672688751614429318505760339776894237948416029603082954625 : ℚ) / 22835963083295358096932575511191922182123945984
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source06Column10.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source06Column10.Data.dl⁻¹) * (signedNatPoly [56955974055038758595700325076242105353819361624388863035685333672688751614429318505760339776894237948416029603082954625] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source06Column10.Data.dl⁻¹ * ((56955974055038758595700325076242105353819361624388863035685333672688751614429318505760339776894237948416029603082954625 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column10
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column10.actual_residue
