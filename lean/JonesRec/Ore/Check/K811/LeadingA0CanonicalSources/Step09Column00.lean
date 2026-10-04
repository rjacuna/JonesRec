import JonesRec.Ore.Check.K811.LeadingA0Source09Column00.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column00
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-3371833615253426888971827377886962741334901546852537234970974790356259181305219212728501758796477668032572443911667124898213571404801893980330672151438557184000 : ℚ) / 1
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source09Column00.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source09Column00.Data.dl⁻¹) * (signedNatPoly [0] [3371833615253426888971827377886962741334901546852537234970974790356259181305219212728501758796477668032572443911667124898213571404801893980330672151438557184000]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source09Column00.Data.dl⁻¹ * ((0 : ℚ) - (3371833615253426888971827377886962741334901546852537234970974790356259181305219212728501758796477668032572443911667124898213571404801893980330672151438557184000 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column00
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column00.actual_residue
