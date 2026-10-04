import JonesRec.Ore.Check.K811.LeadingA0Source08Column13.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column13
open Polynomial JonesRec.Ore.Native
def value : ℚ := (190397119297323148529779923735363253456645947667492964168896375836887312411140314534554925 : ℚ) / 16
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source08Column13.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source08Column13.Data.dl⁻¹) * (signedNatPoly [190397119297323148529779923735363253456645947667492964168896375836887312411140314534554925] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source08Column13.Data.dl⁻¹ * ((190397119297323148529779923735363253456645947667492964168896375836887312411140314534554925 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column13
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column13.actual_residue
