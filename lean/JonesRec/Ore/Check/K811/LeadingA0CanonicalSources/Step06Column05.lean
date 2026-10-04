import JonesRec.Ore.Check.K811.LeadingA0Source06Column05.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column05
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-1111466507793448883265285048176798251106864880491899000022294933195197753943691983812564633979617594498323905617645466096857575 : ℚ) / 5708990770823839524233143877797980545530986496
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source06Column05.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source06Column05.Data.dl⁻¹) * (signedNatPoly [0] [1111466507793448883265285048176798251106864880491899000022294933195197753943691983812564633979617594498323905617645466096857575]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source06Column05.Data.dl⁻¹ * ((0 : ℚ) - (1111466507793448883265285048176798251106864880491899000022294933195197753943691983812564633979617594498323905617645466096857575 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column05
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step06Column05.actual_residue
