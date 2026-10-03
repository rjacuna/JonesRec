import JonesRec.Ore.Check.K811.TwoStepPackedA.shifted_leading
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.SignedSourceBinding
import JonesRec.Ore.Sys.ShiftSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift13
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
theorem source_binding : signedNatPoly JonesRec.Ore.Check.K811.TwoStepPackedA.shifted_leading.bp JonesRec.Ore.Check.K811.TwoStepPackedA.shifted_leading.bm = polyOfList (shiftL (2 : ℤ) (JonesRec.Ore.Check.K811.A2 13)) := by
  have h : ∀ j : Fin 115, (JonesRec.Ore.Check.K811.TwoStepPackedA.shifted_leading.bp.getD j.val 0 : ℤ) -
      (JonesRec.Ore.Check.K811.TwoStepPackedA.shifted_leading.bm.getD j.val 0 : ℤ) = (shiftL (2 : ℤ) (JonesRec.Ore.Check.K811.A2 13)).getD j.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro j hj
  exact h ⟨j, by change j < 115 at hj; exact hj⟩
theorem mapped_binding : (signedNatPoly JonesRec.Ore.Check.K811.TwoStepPackedA.shifted_leading.bp JonesRec.Ore.Check.K811.TwoStepPackedA.shifted_leading.bm).map (Int.castRingHom ℚ) =
    shiftPoly (2 : ℚ) ((polyOfList (JonesRec.Ore.Check.K811.A2 13)).map (Int.castRingHom ℚ)) := by
  rw [source_binding, mapped_shiftL_source]
  norm_num
end JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift13
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift13.source_binding
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift13.mapped_binding
