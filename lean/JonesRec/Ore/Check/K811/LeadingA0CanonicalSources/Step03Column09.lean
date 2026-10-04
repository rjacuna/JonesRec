import JonesRec.Ore.Check.K811.LeadingA0Source03Column09.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column09
open Polynomial JonesRec.Ore.Native
def value : ℚ := (20037956426551236623749407550451753593684911896297035736829863194527841321426738010706454097345032081660615562513606210684085829077674037768525 : ℚ) / 4809815209520810450717656262224562232065397860164239095208531909697964083434718092213655548692006303809402830848
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source03Column09.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source03Column09.Data.dl⁻¹) * (signedNatPoly [20037956426551236623749407550451753593684911896297035736829863194527841321426738010706454097345032081660615562513606210684085829077674037768525] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source03Column09.Data.dl⁻¹ * ((20037956426551236623749407550451753593684911896297035736829863194527841321426738010706454097345032081660615562513606210684085829077674037768525 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column09
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column09.actual_residue
