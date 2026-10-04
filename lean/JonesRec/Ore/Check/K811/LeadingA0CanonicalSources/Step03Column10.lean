import JonesRec.Ore.Check.K811.LeadingA0Source03Column10.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column10
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-872485984670953126232808288527351525539811892695984464830052721473446561331243181255196221313853720640323721053427582753226784258418000466577875 : ℚ) / 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636224
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source03Column10.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source03Column10.Data.dl⁻¹) * (signedNatPoly [0] [872485984670953126232808288527351525539811892695984464830052721473446561331243181255196221313853720640323721053427582753226784258418000466577875]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source03Column10.Data.dl⁻¹ * ((0 : ℚ) - (872485984670953126232808288527351525539811892695984464830052721473446561331243181255196221313853720640323721053427582753226784258418000466577875 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column10
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column10.actual_residue
