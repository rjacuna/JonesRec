import JonesRec.Ore.Native.Phi0Div

/-! Integer-list substitutions commute with rational coefficient lifting.
This connects the shifted integer factors in a packed multiplication witness
to the actual rational companion-matrix coefficients. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.Sys JonesRec.Ore.DCurv

lemma shiftAux_map_intCast (a pw : ℤ) (source : List ℤ) :
    (shiftAux a pw source).map (Int.cast : ℤ → ℚ) =
      shiftAux (a : ℚ) (pw : ℚ) (source.map (Int.cast : ℤ → ℚ)) := by
  induction source generalizing pw with
  | nil => simp [shiftAux]
  | cons c source ih => simp [shiftAux, ih, Int.cast_mul]

theorem mapped_shiftL_source (a : ℤ) (source : List ℤ) :
    (polyOfList (shiftL a source)).map (Int.castRingHom ℚ) =
      shiftPoly (a : ℚ) ((polyOfList source).map (Int.castRingHom ℚ)) := by
  rw [← polyL_map_intCast']
  have h : (shiftL a source).map (Int.cast : ℤ → ℚ) =
      shiftL (a : ℚ) (source.map (Int.cast : ℤ → ℚ)) := by
    simpa only [shiftL, Int.cast_one] using shiftAux_map_intCast a 1 source
  rw [h, polyL_shiftL, polyL_map_intCast']
  rfl

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.shiftAux_map_intCast
#print axioms JonesRec.Ore.Native.mapped_shiftL_source
