import JonesRec.Ore.Check.K811.TwoStepPackedR.balance_1
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Sys.SignedSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.TwoStepPackedR.SourceBindings.Source12
open JonesRec.Ore.Native JonesRec.Ore.DCurv
theorem source_binding : signedNatPoly JonesRec.Ore.Check.K811.TwoStepPackedR.balance_1.cp JonesRec.Ore.Check.K811.TwoStepPackedR.balance_1.cm = polyOfList (JonesRec.Ore.Check.K811.Rl 12) := by
  have h : ∀ j : Fin 250,
      (JonesRec.Ore.Check.K811.TwoStepPackedR.balance_1.cp.getD j.val 0 : ℤ) - (JonesRec.Ore.Check.K811.TwoStepPackedR.balance_1.cm.getD j.val 0 : ℤ) = (JonesRec.Ore.Check.K811.Rl 12).getD j.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro i hi
  exact h ⟨i, by change i < 250 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.TwoStepPackedR.SourceBindings.Source12
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedR.SourceBindings.Source12.source_binding
