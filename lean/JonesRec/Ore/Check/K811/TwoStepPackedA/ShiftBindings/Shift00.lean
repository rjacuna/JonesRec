import JonesRec.Ore.Check.K811.TwoStepPackedA.balance_1
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.SignedSourceBinding
import JonesRec.Ore.Sys.ShiftSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift00
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
theorem source_binding : signedNatPoly JonesRec.Ore.Check.K811.TwoStepPackedA.balance_1.dp JonesRec.Ore.Check.K811.TwoStepPackedA.balance_1.dm = polyOfList (shiftL (2 : ℤ) (JonesRec.Ore.Check.K811.A2 0)) := by
  have h : ∀ j : Fin 139, (JonesRec.Ore.Check.K811.TwoStepPackedA.balance_1.dp.getD j.val 0 : ℤ) -
      (JonesRec.Ore.Check.K811.TwoStepPackedA.balance_1.dm.getD j.val 0 : ℤ) = (shiftL (2 : ℤ) (JonesRec.Ore.Check.K811.A2 0)).getD j.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro j hj
  exact h ⟨j, by change j < 139 at hj; exact hj⟩
theorem mapped_binding : (signedNatPoly JonesRec.Ore.Check.K811.TwoStepPackedA.balance_1.dp JonesRec.Ore.Check.K811.TwoStepPackedA.balance_1.dm).map (Int.castRingHom ℚ) =
    shiftPoly (2 : ℚ) ((polyOfList (JonesRec.Ore.Check.K811.A2 0)).map (Int.castRingHom ℚ)) := by
  rw [source_binding, mapped_shiftL_source]
  norm_num
end JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift00
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift00.source_binding
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.ShiftBindings.Shift00.mapped_binding
