import JonesRec.Ore.Check.K811.LeadingA0Source10Column11.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step10Column11
open Polynomial JonesRec.Ore.Native
def value : ℚ := (5254234265928600077386620332053906874071100516949857537325529901218525484283124612894892779837938031264543216856931969214930978231538266940416185857480536003419784045909770240 : ℚ) / 1
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source10Column11.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source10Column11.Data.dl⁻¹) * (signedNatPoly [5254234265928600077386620332053906874071100516949857537325529901218525484283124612894892779837938031264543216856931969214930978231538266940416185857480536003419784045909770240] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source10Column11.Data.dl⁻¹ * ((5254234265928600077386620332053906874071100516949857537325529901218525484283124612894892779837938031264543216856931969214930978231538266940416185857480536003419784045909770240 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step10Column11
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step10Column11.actual_residue
