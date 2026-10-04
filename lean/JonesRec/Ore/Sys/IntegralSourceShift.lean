import JonesRec.Ore.Sys.SignedShiftedSourceBinding
import JonesRec.Ore.DCurvGlue
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.DCurv

theorem mapped_integral_source_shift (source : List ℤ) (step : ℕ) :
    ((polyOfList source).comp (C (2 ^ step : ℤ) * X)).map (Int.castRingHom ℚ) =
      shiftPoly (2 ^ step : ℚ) ((polyOfList source).map (Int.castRingHom ℚ)) := by
  change _ = ((polyOfList source).map (Int.castRingHom ℚ)).comp (C (2 ^ step : ℚ) * X)
  rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  have hc : (Int.castRingHom ℚ) (2 ^ step : ℤ) = (2 ^ step : ℚ) := by
    rw [map_pow]
    rfl
  rw [hc]

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.mapped_integral_source_shift
