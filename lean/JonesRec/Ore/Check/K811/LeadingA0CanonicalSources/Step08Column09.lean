import JonesRec.Ore.Check.K811.LeadingA0Source08Column09.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column09
open Polynomial JonesRec.Ore.Native
def value : ℚ := (323815532753603325769069743721737429640740797568671645562915543226480534519885631880427454232680925492265831155458846756847310454813729745612075 : ℚ) / 1099511627776
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source08Column09.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source08Column09.Data.dl⁻¹) * (signedNatPoly [323815532753603325769069743721737429640740797568671645562915543226480534519885631880427454232680925492265831155458846756847310454813729745612075] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source08Column09.Data.dl⁻¹ * ((323815532753603325769069743721737429640740797568671645562915543226480534519885631880427454232680925492265831155458846756847310454813729745612075 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column09
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column09.actual_residue
