import JonesRec.Ore.Check.K811.LeadingA0Source09Column02.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column02
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-46497430459654497464397888372246022282060289311787273860667495378240064416755550754093355811084872042270074676434210084431271728596052335096954299099692875674186547200 : ℚ) / 1
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source09Column02.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source09Column02.Data.dl⁻¹) * (signedNatPoly [0] [46497430459654497464397888372246022282060289311787273860667495378240064416755550754093355811084872042270074676434210084431271728596052335096954299099692875674186547200]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source09Column02.Data.dl⁻¹ * ((0 : ℚ) - (46497430459654497464397888372246022282060289311787273860667495378240064416755550754093355811084872042270074676434210084431271728596052335096954299099692875674186547200 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column02
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step09Column02.actual_residue
