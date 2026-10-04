import JonesRec.Ore.Check.K811.LeadingA0Source05Column12.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column12
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-3928415808476368425726404158620214849106516902182814240416801383649577972830946626271213203483140103615354975 : ℚ) / 210624583337114373395836055367340864637790190801098222508621955072
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source05Column12.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source05Column12.Data.dl⁻¹) * (signedNatPoly [0] [3928415808476368425726404158620214849106516902182814240416801383649577972830946626271213203483140103615354975]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source05Column12.Data.dl⁻¹ * ((0 : ℚ) - (3928415808476368425726404158620214849106516902182814240416801383649577972830946626271213203483140103615354975 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column12
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column12.actual_residue
