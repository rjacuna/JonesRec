import JonesRec.Ore.Check.K811.LeadingA0Source06Column06.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column06
open Polynomial JonesRec.Ore.Native
def value : ℚ := (15339153923089560861456900268207961024284367403341629107620999494062774960856045450633344088346143229455204119755053604553525 : ℚ) / 10889035741470030830827987437816582766592
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source06Column06.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source06Column06.Data.dl⁻¹) * (signedNatPoly [15339153923089560861456900268207961024284367403341629107620999494062774960856045450633344088346143229455204119755053604553525] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source06Column06.Data.dl⁻¹ * ((15339153923089560861456900268207961024284367403341629107620999494062774960856045450633344088346143229455204119755053604553525 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column06
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column06.actual_residue
