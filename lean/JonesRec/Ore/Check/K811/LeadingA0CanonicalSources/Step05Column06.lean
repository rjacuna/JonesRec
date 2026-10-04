import JonesRec.Ore.Check.K811.LeadingA0Source05Column06.Data
import JonesRec.Ore.Sys.SignedConstantPolynomial
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column06
open Polynomial JonesRec.Ore.Native
def value : ℚ := (-1111466507793448883265285048176798251106864880491899000022294933195197753943691983812564633979617594498323905617645466096857575 : ℚ) / 26959946667150639794667015087019630673637144422540572481103610249216
theorem actual_residue : JonesRec.Ore.Check.K811.LeadingA0Source05Column06.Data.smallResidue = C value := by
  change C (JonesRec.Ore.Check.K811.LeadingA0Source05Column06.Data.dl⁻¹) * (signedNatPoly [0] [1111466507793448883265285048176798251106864880491899000022294933195197753943691983812564633979617594498323905617645466096857575]).map (Int.castRingHom ℚ) = C value
  rw [constant_scaled_singletons]
  have h : JonesRec.Ore.Check.K811.LeadingA0Source05Column06.Data.dl⁻¹ * ((0 : ℚ) - (1111466507793448883265285048176798251106864880491899000022294933195197753943691983812564633979617594498323905617645466096857575 : ℚ)) = value := by decide +kernel
  exact congrArg C h
end JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column06
#print axioms JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step05Column06.actual_residue
