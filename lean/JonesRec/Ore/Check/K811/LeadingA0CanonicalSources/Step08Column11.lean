import JonesRec.Ore.Check.K811.LeadingA0Source08Column11.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column11
open Polynomial JonesRec.Ore.Native
def value : ℚ := (399008727168805642489440217576927525556035506842064643552253319034233544941166038976920573804215362269684923837686950207974625 : ℚ) / 4294967296
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source08Column11.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source08Column11.Data.dl⁻¹) * (signedNatPoly [399008727168805642489440217576927525556035506842064643552253319034233544941166038976920573804215362269684923837686950207974625] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source08Column11.Data.dl⁻¹ * ((399008727168805642489440217576927525556035506842064643552253319034233544941166038976920573804215362269684923837686950207974625 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column11
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column11.actual_residue
