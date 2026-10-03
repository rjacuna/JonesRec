import JonesRec.Ore.Check.K811.TwoStepPackedA.balance_12
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.SignedSourceBinding
import JonesRec.Ore.Sys.ShiftSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift11
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
theorem source_binding : signedNatPoly JonesRec.Ore.Check.K811.TwoStepPackedA.balance_12.dp JonesRec.Ore.Check.K811.TwoStepPackedA.balance_12.dm = polyOfList (shiftL (2 : ℤ) (JonesRec.Ore.Check.K811.A2 11)) := by
  have h : ∀ j : Fin 127, (JonesRec.Ore.Check.K811.TwoStepPackedA.balance_12.dp.getD j.val 0 : ℤ) -
      (JonesRec.Ore.Check.K811.TwoStepPackedA.balance_12.dm.getD j.val 0 : ℤ) = (shiftL (2 : ℤ) (JonesRec.Ore.Check.K811.A2 11)).getD j.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro j hj
  exact h ⟨j, by change j < 127 at hj; exact hj⟩
theorem mapped_binding : (signedNatPoly JonesRec.Ore.Check.K811.TwoStepPackedA.balance_12.dp JonesRec.Ore.Check.K811.TwoStepPackedA.balance_12.dm).map (Int.castRingHom ℚ) =
    shiftPoly (2 : ℚ) ((polyOfList (JonesRec.Ore.Check.K811.A2 11)).map (Int.castRingHom ℚ)) := by
  rw [source_binding, mapped_shiftL_source]
  norm_num
end JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift11
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift11.source_binding
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift11.mapped_binding
