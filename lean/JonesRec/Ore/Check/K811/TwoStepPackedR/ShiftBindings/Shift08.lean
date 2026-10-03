import JonesRec.Ore.Check.K811.TwoStepPackedR.balance_9
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Sys.SignedSourceBinding
import JonesRec.Ore.Sys.ShiftSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.TwoStepPackedR.ShiftBindings.Shift08
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
theorem source_binding : signedNatPoly JonesRec.Ore.Check.K811.TwoStepPackedR.balance_9.dp JonesRec.Ore.Check.K811.TwoStepPackedR.balance_9.dm =
    polyOfList (shiftL (2 : ℤ) (JonesRec.Ore.Check.K811.Rl 8)) := by
  have h : ∀ j : Fin 271,
      (JonesRec.Ore.Check.K811.TwoStepPackedR.balance_9.dp.getD j.val 0 : ℤ) - (JonesRec.Ore.Check.K811.TwoStepPackedR.balance_9.dm.getD j.val 0 : ℤ) =
      (shiftL (2 : ℤ) (JonesRec.Ore.Check.K811.Rl 8)).getD j.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro i hi
  exact h ⟨i, by change i < 271 at hi; exact hi⟩
theorem mapped_binding : (signedNatPoly JonesRec.Ore.Check.K811.TwoStepPackedR.balance_9.dp JonesRec.Ore.Check.K811.TwoStepPackedR.balance_9.dm).map (Int.castRingHom ℚ) =
    shiftPoly (2 : ℚ) ((polyOfList (JonesRec.Ore.Check.K811.Rl 8)).map (Int.castRingHom ℚ)) := by
  rw [source_binding, mapped_shiftL_source]
  norm_num
end JonesRec.Ore.Check.K811.TwoStepPackedR.ShiftBindings.Shift08
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedR.ShiftBindings.Shift08.source_binding
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedR.ShiftBindings.Shift08.mapped_binding
