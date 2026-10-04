import JonesRec.Ore.Check.K811.LeadingA0Source06Column00.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column00
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-5456970203481176074008533519173898595310927134360487431323338758724979104522838559359428469746125 : ℚ) / 348449143727040986586495598010130648530944
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source06Column00.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source06Column00.Data.dl⁻¹) * (signedNatPoly [0] [5456970203481176074008533519173898595310927134360487431323338758724979104522838559359428469746125]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source06Column00.Data.dl⁻¹ * ((0 : ℚ) - (5456970203481176074008533519173898595310927134360487431323338758724979104522838559359428469746125 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column00
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column00.actual_residue
