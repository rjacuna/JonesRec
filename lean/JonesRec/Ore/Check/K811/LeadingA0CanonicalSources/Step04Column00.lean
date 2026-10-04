import JonesRec.Ore.Check.K811.LeadingA0Source04Column00.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column00
open Polynomial JonesRec.Ore.Native
def value : ℚ := (3523487464065413921282935939404727332204537941024148733811987112392608686094407907575 : ℚ) / 15177100720513508366558296147058741458143803430094840009779784451085189728165691392
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source04Column00.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source04Column00.Data.dl⁻¹) * (signedNatPoly [3523487464065413921282935939404727332204537941024148733811987112392608686094407907575] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source04Column00.Data.dl⁻¹ * ((3523487464065413921282935939404727332204537941024148733811987112392608686094407907575 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column00
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column00.actual_residue
