import JonesRec.Ore.Check.K811.LeadingA0Source02Column01.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step02Column01
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-106658373090745023236483841672611605262718186575090373557076171299571938591632395153587880122362305577060695118870587447855 : ℚ) / 1560874275157996115690798614896583152874299071332485575429578479812685869409882810060153051531745985579913465560703311447723987839644142653145088
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source02Column01.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source02Column01.Data.dl⁻¹) * (signedNatPoly [0] [106658373090745023236483841672611605262718186575090373557076171299571938591632395153587880122362305577060695118870587447855]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source02Column01.Data.dl⁻¹ * ((0 : ℚ) - (106658373090745023236483841672611605262718186575090373557076171299571938591632395153587880122362305577060695118870587447855 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step02Column01
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step02Column01.actual_residue
