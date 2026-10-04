import JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column13
open Polynomial JonesRec.Ore.Native
def value : ℚ := (721157322214969324262121677393304020974337227200956678943664861290934329406628026150737190441528445506642035572946783373395634125 : ℚ) / 1231312693637327475383720003129487931408741852202045208373384168882678805359287831606695820465153613775207124697088
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Data.dl⁻¹) * (signedNatPoly [721157322214969324262121677393304020974337227200956678943664861290934329406628026150737190441528445506642035572946783373395634125] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Data.dl⁻¹ * ((721157322214969324262121677393304020974337227200956678943664861290934329406628026150737190441528445506642035572946783373395634125 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column13
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column13.actual_residue
