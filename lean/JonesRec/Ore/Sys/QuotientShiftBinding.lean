import JonesRec.Ore.Sys.ShiftSourceBinding
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.Sys JonesRec.Ore.DCurv
/-- A checked integer source-cache equality supplies the actual shifted
coefficient required by a companion quotient checkpoint. -/
theorem phiM_of_shifted_integer_source (M cs : List ℚ) (source : List ℤ) (a : ℤ)
    (h : phiM M cs = phiM M ((shiftL a source).map (Int.cast : ℤ → ℚ))) :
    phiM M cs = Ideal.Quotient.mk _
      (((polyOfList source).map (Int.castRingHom ℚ)).comp (C (a : ℚ) * X)) := by
  simp only [phiM, polyL_map_intCast', mapped_shiftL_source] at h
  exact h
end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.phiM_of_shifted_integer_source
