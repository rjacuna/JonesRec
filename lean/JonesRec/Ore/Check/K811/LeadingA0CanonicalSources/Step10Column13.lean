import JonesRec.Ore.Check.K811.LeadingA0Source10Column13.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step10Column13
open Polynomial JonesRec.Ore.Native
def value : ℚ := (41642302431110673283157316948120748129690173818461163524991633834868833128231800668658580884643899373812838345185274724493800782456632115200 : ℚ) / 1
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source10Column13.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source10Column13.Data.dl⁻¹) * (signedNatPoly [41642302431110673283157316948120748129690173818461163524991633834868833128231800668658580884643899373812838345185274724493800782456632115200] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source10Column13.Data.dl⁻¹ * ((41642302431110673283157316948120748129690173818461163524991633834868833128231800668658580884643899373812838345185274724493800782456632115200 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step10Column13
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step10Column13.actual_residue
