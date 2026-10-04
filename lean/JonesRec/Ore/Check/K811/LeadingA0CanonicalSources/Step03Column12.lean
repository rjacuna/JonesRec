import JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column12
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-176106985940793594356323190114830978716764128205319566123584764280845564590575863024474212514956086997383093713604809195211664823417190125 : ℚ) / 157608024785577916849116160400574455220318957081861786671793173616982887085988842445657065019539662563226511961227264
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Data.dl⁻¹) * (signedNatPoly [0] [176106985940793594356323190114830978716764128205319566123584764280845564590575863024474212514956086997383093713604809195211664823417190125]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Data.dl⁻¹ * ((0 : ℚ) - (176106985940793594356323190114830978716764128205319566123584764280845564590575863024474212514956086997383093713604809195211664823417190125 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column12
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step03Column12.actual_residue
