import JonesRec.Ore.Check.K811.LeadingA0Source06Column09.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column09
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-128490965755603445260767561741440629182254936300925643404440447782985750069346854412852043445933350214875320496361338352596425 : ℚ) / 365375409332725729550921208179070754913983135744
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source06Column09.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source06Column09.Data.dl⁻¹) * (signedNatPoly [0] [128490965755603445260767561741440629182254936300925643404440447782985750069346854412852043445933350214875320496361338352596425]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source06Column09.Data.dl⁻¹ * ((0 : ℚ) - (128490965755603445260767561741440629182254936300925643404440447782985750069346854412852043445933350214875320496361338352596425 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column09
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column09.actual_residue
