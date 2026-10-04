import JonesRec.Ore.Check.K811.LeadingA0Source07Column13.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column13
open Polynomial JonesRec.Ore.Native
def value : ℚ := (3523487464065413921282935939404727332204537941024148733811987112392608686094407907575 : ℚ) / 144115188075855872
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source07Column13.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source07Column13.Data.dl⁻¹) * (signedNatPoly [3523487464065413921282935939404727332204537941024148733811987112392608686094407907575] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source07Column13.Data.dl⁻¹ * ((3523487464065413921282935939404727332204537941024148733811987112392608686094407907575 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column13
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step07Column13.actual_residue
