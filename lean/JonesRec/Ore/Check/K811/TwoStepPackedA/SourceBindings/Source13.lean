import JonesRec.Ore.Check.K811.TwoStepPackedA.balance_1
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.SignedSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source13
open JonesRec.Ore.Native JonesRec.Ore.DCurv
theorem source_binding : signedNatPoly JonesRec.Ore.Check.K811.TwoStepPackedA.balance_1.cp JonesRec.Ore.Check.K811.TwoStepPackedA.balance_1.cm = polyOfList (JonesRec.Ore.Check.K811.A2 13) := by
  have h : ∀ j : Fin 115, (JonesRec.Ore.Check.K811.TwoStepPackedA.balance_1.cp.getD j.val 0 : ℤ) -
      (JonesRec.Ore.Check.K811.TwoStepPackedA.balance_1.cm.getD j.val 0 : ℤ) = (JonesRec.Ore.Check.K811.A2 13).getD j.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro i hi
  exact h ⟨i, by change i < 115 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source13
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source13.source_binding
