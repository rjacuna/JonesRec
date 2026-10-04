import JonesRec.Ore.Check.K811.LeadingA0Source04Column08.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column08
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-1066724092878453279096828227593473397224704384854047294638837415183363327169520035368167723785027561303367745670001448869883186075 : ℚ) / 15541351137805832567355695254588151253139254712417116170014499277911234281641667985408
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source04Column08.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source04Column08.Data.dl⁻¹) * (signedNatPoly [0] [1066724092878453279096828227593473397224704384854047294638837415183363327169520035368167723785027561303367745670001448869883186075]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source04Column08.Data.dl⁻¹ * ((0 : ℚ) - (1066724092878453279096828227593473397224704384854047294638837415183363327169520035368167723785027561303367745670001448869883186075 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column08
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step04Column08.actual_residue
