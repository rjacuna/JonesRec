import JonesRec.Ore.Check.K811.LeadingA0Source08Column00.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column00
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-721157322214969324262121677393304020974337227200956678943664861290934329406628026150737190441528445506642035572946783373395634125 : ℚ) / 524288
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source08Column00.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source08Column00.Data.dl⁻¹) * (signedNatPoly [0] [721157322214969324262121677393304020974337227200956678943664861290934329406628026150737190441528445506642035572946783373395634125]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source08Column00.Data.dl⁻¹ * ((0 : ℚ) - (721157322214969324262121677393304020974337227200956678943664861290934329406628026150737190441528445506642035572946783373395634125 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column00
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column00.actual_residue
