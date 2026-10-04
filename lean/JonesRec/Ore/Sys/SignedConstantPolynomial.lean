import JonesRec.Ore.Sys.SignedSourceBinding
import JonesRec.Ore.Native.PolyMod
namespace JonesRec.Ore.Native
open Polynomial

theorem mapped_signed_singletons (a b : ℕ) :
    (signedNatPoly [a] [b]).map (Int.castRingHom ℚ) = C ((a : ℚ) - (b : ℚ)) := by
  simp [signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.poly]

theorem constant_scaled_singletons (a b : ℕ) (d : ℚ) :
    C d * (signedNatPoly [a] [b]).map (Int.castRingHom ℚ) = C (d * ((a : ℚ) - (b : ℚ))) := by
  rw [mapped_signed_singletons, ← C_mul]

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.mapped_signed_singletons
#print axioms JonesRec.Ore.Native.constant_scaled_singletons
