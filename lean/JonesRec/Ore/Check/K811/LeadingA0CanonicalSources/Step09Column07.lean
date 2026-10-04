import JonesRec.Ore.Check.K811.LeadingA0Source09Column07.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column07
open Polynomial JonesRec.Ore.Native
def value : ℚ := (233107242786700436961342040978887402314333423355651579841052591524051589660900225349158238879829883021720774695731321769619496059287132970586606189397335687632073237093600 : ℚ) / 1
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source09Column07.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source09Column07.Data.dl⁻¹) * (signedNatPoly [233107242786700436961342040978887402314333423355651579841052591524051589660900225349158238879829883021720774695731321769619496059287132970586606189397335687632073237093600] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source09Column07.Data.dl⁻¹ * ((233107242786700436961342040978887402314333423355651579841052591524051589660900225349158238879829883021720774695731321769619496059287132970586606189397335687632073237093600 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column07
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column07.actual_residue
