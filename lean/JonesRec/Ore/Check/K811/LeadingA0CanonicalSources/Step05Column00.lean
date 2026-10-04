import JonesRec.Ore.Check.K811.LeadingA0Source05Column00.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column00
open Polynomial JonesRec.Ore.Native
def value : ℚ := (102990880458300394299835705779796543011628627584317112655681309185602468703759287609004525 : ℚ) / 200867255532373784442745261542645325315275374222849104412672
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source05Column00.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source05Column00.Data.dl⁻¹) * (signedNatPoly [102990880458300394299835705779796543011628627584317112655681309185602468703759287609004525] [0]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source05Column00.Data.dl⁻¹ * ((102990880458300394299835705779796543011628627584317112655681309185602468703759287609004525 : ℚ) - (0 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column00
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column00.actual_residue
