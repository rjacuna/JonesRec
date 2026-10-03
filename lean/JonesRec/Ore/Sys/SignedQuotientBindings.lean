import JonesRec.Ore.Sys.SignedSourceBinding
import JonesRec.Ore.Native.PolyMod

/-! Coefficient-level bindings for integer quotient witnesses. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.DCurv JonesRec.Ore.Sys

lemma mapped_polyOfList_scale (a : ℤ) (source : List ℤ) :
    (polyOfList (source.map (a * ·))).map (Int.castRingHom ℚ) =
      C (a : ℚ) * polyL (source.map (Int.cast : ℤ → ℚ)) := by
  rw [← polyL_map_intCast']
  have h : (source.map (a * ·)).map (Int.cast : ℤ → ℚ) =
      (source.map (Int.cast : ℤ → ℚ)).map ((a : ℚ) * ·) := by
    simp only [List.map_map, Function.comp_def, Int.cast_mul]
  rw [h, polyL_map_mul]

theorem mapped_signedNatPoly_eq_scaled_list
    (plus minus : List ℕ) (a : ℚ) (target : List ℚ)
    (h : ∀ i < max plus.length (max minus.length target.length),
      (((plus.getD i 0 : ℤ) - (minus.getD i 0 : ℤ) : ℤ) : ℚ) = a * target.getD i 0) :
    (signedNatPoly plus minus).map (Int.castRingHom ℚ) = C a * polyL target := by
  ext i
  rw [Polynomial.coeff_map, coeff_signedNatPoly, coeff_C_mul, coeff_polyL]
  by_cases hi : i < max plus.length (max minus.length target.length)
  · exact h i hi
  · have hp : plus.length ≤ i := by omega
    have hm : minus.length ≤ i := by omega
    have hs : target.length ≤ i := by omega
    rw [List.getD_eq_default _ _ hp, List.getD_eq_default _ _ hm,
      List.getD_eq_default _ _ hs]
    norm_num

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.mapped_polyOfList_scale
#print axioms JonesRec.Ore.Native.mapped_signedNatPoly_eq_scaled_list
