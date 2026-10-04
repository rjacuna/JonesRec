import JonesRec.Ore.Check.K811.LeadingA0Source10Column12.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step10Column12
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-217108756363221879213019996275344811471402029052278940109724189113439005794713711400912637094019250545308384738741465545225382649053477963009963780909039616000 : ℚ) / 1
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source10Column12.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source10Column12.Data.dl⁻¹) * (signedNatPoly [0] [217108756363221879213019996275344811471402029052278940109724189113439005794713711400912637094019250545308384738741465545225382649053477963009963780909039616000]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source10Column12.Data.dl⁻¹ * ((0 : ℚ) - (217108756363221879213019996275344811471402029052278940109724189113439005794713711400912637094019250545308384738741465545225382649053477963009963780909039616000 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step10Column12
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step10Column12.actual_residue
