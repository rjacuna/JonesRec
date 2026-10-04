import JonesRec.Ore.Check.K811.LeadingA0Source06Column03.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column03
open Polynomial JonesRec.Ore.Native
def value : ℚ := (128490965755603445260767561741440629182254936300925643404440447782985750069346854412852043445933350214875320496361338352596425 : ℚ) / 365375409332725729550921208179070754913983135744
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source06Column03.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source06Column03.Data.dl⁻¹) * (signedNatPoly [128490965755603445260767561741440629182254936300925643404440447782985750069346854412852043445933350214875320496361338352596425] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source06Column03.Data.dl⁻¹ * ((128490965755603445260767561741440629182254936300925643404440447782985750069346854412852043445933350214875320496361338352596425 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column03
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column03.actual_residue
