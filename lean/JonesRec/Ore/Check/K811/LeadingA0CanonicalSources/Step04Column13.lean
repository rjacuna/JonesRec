import JonesRec.Ore.Check.K811.LeadingA0Source04Column13.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column13
open Polynomial JonesRec.Ore.Native
def value : ℚ := (634680857729776195141443046699335581552646136450057183810076959497360474152201818365980089755033647424751873875 : ℚ) / 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528896
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source04Column13.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source04Column13.Data.dl⁻¹) * (signedNatPoly [634680857729776195141443046699335581552646136450057183810076959497360474152201818365980089755033647424751873875] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source04Column13.Data.dl⁻¹ * ((634680857729776195141443046699335581552646136450057183810076959497360474152201818365980089755033647424751873875 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column13
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column13.actual_residue
