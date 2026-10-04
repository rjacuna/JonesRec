import JonesRec.Ore.Check.K811.LeadingA0Source03Column03.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column03
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-9945170529351278945584638192260271568498134275837361095972296927880345260959819939866190155281945101426006653529413075637137809100827258125 : ℚ) / 10328999512347634358623676688012047497318823171316894051322637426162590488067364778518581413120551325743612687890989973504
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source03Column03.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source03Column03.Data.dl⁻¹) * (signedNatPoly [0] [9945170529351278945584638192260271568498134275837361095972296927880345260959819939866190155281945101426006653529413075637137809100827258125]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source03Column03.Data.dl⁻¹ * ((0 : ℚ) - (9945170529351278945584638192260271568498134275837361095972296927880345260959819939866190155281945101426006653529413075637137809100827258125 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column03
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column03.actual_residue
