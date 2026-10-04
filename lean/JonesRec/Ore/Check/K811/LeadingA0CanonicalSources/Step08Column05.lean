import JonesRec.Ore.Check.K811.LeadingA0Source08Column05.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column05
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-872485984670953126232808288527351525539811892695984464830052721473446561331243181255196221313853720640323721053427582753226784258418000466577875 : ℚ) / 1073741824
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source08Column05.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source08Column05.Data.dl⁻¹) * (signedNatPoly [0] [872485984670953126232808288527351525539811892695984464830052721473446561331243181255196221313853720640323721053427582753226784258418000466577875]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source08Column05.Data.dl⁻¹ * ((0 : ℚ) - (872485984670953126232808288527351525539811892695984464830052721473446561331243181255196221313853720640323721053427582753226784258418000466577875 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column05
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step08Column05.actual_residue
