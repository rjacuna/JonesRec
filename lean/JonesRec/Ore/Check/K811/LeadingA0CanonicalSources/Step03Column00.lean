import JonesRec.Ore.Check.K811.LeadingA0Source03Column00.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column00
open Polynomial JonesRec.Ore.Native
def value : ℚ := (190397119297323148529779923735363253456645947667492964168896375836887312411140314534554925 : ℚ) / 37576681324381331646231689548629392438010920782533117931316655544515344401833735095419183974156299248510959616
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source03Column00.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source03Column00.Data.dl⁻¹) * (signedNatPoly [190397119297323148529779923735363253456645947667492964168896375836887312411140314534554925] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source03Column00.Data.dl⁻¹ * ((190397119297323148529779923735363253456645947667492964168896375836887312411140314534554925 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column00
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column00.actual_residue
