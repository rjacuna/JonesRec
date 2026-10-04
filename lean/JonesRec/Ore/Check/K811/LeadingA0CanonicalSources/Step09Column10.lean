import JonesRec.Ore.Check.K811.LeadingA0Source09Column10.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column10
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-32967252267924015840843123234874641955743779212455420932284693146303712013051793565287709033162881174417184041413446223432079144961969722200309849585888956815 : ℚ) / 16
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source09Column10.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source09Column10.Data.dl⁻¹) * (signedNatPoly [0] [32967252267924015840843123234874641955743779212455420932284693146303712013051793565287709033162881174417184041413446223432079144961969722200309849585888956815]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source09Column10.Data.dl⁻¹ * ((0 : ℚ) - (32967252267924015840843123234874641955743779212455420932284693146303712013051793565287709033162881174417184041413446223432079144961969722200309849585888956815 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column10
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column10.actual_residue
