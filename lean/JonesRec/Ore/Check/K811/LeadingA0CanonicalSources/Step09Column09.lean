import JonesRec.Ore.Check.K811.LeadingA0Source09Column09.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column09
open Polynomial JonesRec.Ore.Native
def value : ℚ := (7937888853097290820376157148770897095980960675293861331324918516214054818609565857899578020481138550720865172501104734545633443570058087350315689894974414762654025 : ℚ) / 4
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source09Column09.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source09Column09.Data.dl⁻¹) * (signedNatPoly [7937888853097290820376157148770897095980960675293861331324918516214054818609565857899578020481138550720865172501104734545633443570058087350315689894974414762654025] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source09Column09.Data.dl⁻¹ * ((7937888853097290820376157148770897095980960675293861331324918516214054818609565857899578020481138550720865172501104734545633443570058087350315689894974414762654025 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column09
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column09.actual_residue
