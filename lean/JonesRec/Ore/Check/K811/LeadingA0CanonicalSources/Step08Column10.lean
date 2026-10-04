import JonesRec.Ore.Check.K811.LeadingA0Source08Column10.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column10
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-9945170529351278945584638192260271568498134275837361095972296927880345260959819939866190155281945101426006653529413075637137809100827258125 : ℚ) / 4398046511104
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source08Column10.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source08Column10.Data.dl⁻¹) * (signedNatPoly [0] [9945170529351278945584638192260271568498134275837361095972296927880345260959819939866190155281945101426006653529413075637137809100827258125]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source08Column10.Data.dl⁻¹ * ((0 : ℚ) - (9945170529351278945584638192260271568498134275837361095972296927880345260959819939866190155281945101426006653529413075637137809100827258125 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column10
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column10.actual_residue
