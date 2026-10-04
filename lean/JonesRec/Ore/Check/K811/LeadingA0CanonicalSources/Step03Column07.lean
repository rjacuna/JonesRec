import JonesRec.Ore.Check.K811.LeadingA0Source03Column07.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column07
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-6837680066279642161256408294196396996380086380252584873556246600537914795045977451909336670895468132988233437318183735132735811146795580753125 : ℚ) / 630432099142311667396464641602297820881275828327447146687172694467931548343955369782628260078158650252906047844909056
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source03Column07.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source03Column07.Data.dl⁻¹) * (signedNatPoly [0] [6837680066279642161256408294196396996380086380252584873556246600537914795045977451909336670895468132988233437318183735132735811146795580753125]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source03Column07.Data.dl⁻¹ * ((0 : ℚ) - (6837680066279642161256408294196396996380086380252584873556246600537914795045977451909336670895468132988233437318183735132735811146795580753125 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column07
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column07.actual_residue
