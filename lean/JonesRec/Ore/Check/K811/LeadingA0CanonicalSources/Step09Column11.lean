import JonesRec.Ore.Check.K811.LeadingA0Source09Column11.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column11
open Polynomial JonesRec.Ore.Native
def value : ℚ := (1363555551103032693970673736651625634988184778567354063717465485112760959879781673194529873833985828291204576360917970521991663719586164718406400 : ℚ) / 1
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source09Column11.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source09Column11.Data.dl⁻¹) * (signedNatPoly [1363555551103032693970673736651625634988184778567354063717465485112760959879781673194529873833985828291204576360917970521991663719586164718406400] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source09Column11.Data.dl⁻¹ * ((1363555551103032693970673736651625634988184778567354063717465485112760959879781673194529873833985828291204576360917970521991663719586164718406400 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column11
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column11.actual_residue
