import JonesRec.Ore.Check.K811.LeadingA0Source05Column01.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column01
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-5456970203481176074008533519173898595310927134360487431323338758724979104522838559359428469746125 : ℚ) / 1645504557321206042154969182557350504982735865633579863348609024
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source05Column01.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source05Column01.Data.dl⁻¹) * (signedNatPoly [0] [5456970203481176074008533519173898595310927134360487431323338758724979104522838559359428469746125]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source05Column01.Data.dl⁻¹ * ((0 : ℚ) - (5456970203481176074008533519173898595310927134360487431323338758724979104522838559359428469746125 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column01
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column01.actual_residue
