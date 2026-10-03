import JonesRec.Ore.Check.K811.TwoStepPackedA.balance_12
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.SignedSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source12
open JonesRec.Ore.Native JonesRec.Ore.DCurv
theorem source_binding : signedNatPoly JonesRec.Ore.Check.K811.TwoStepPackedA.balance_12.ap JonesRec.Ore.Check.K811.TwoStepPackedA.balance_12.am = polyOfList (JonesRec.Ore.Check.K811.A2 12) := by
  have h : ∀ j : Fin 121, (JonesRec.Ore.Check.K811.TwoStepPackedA.balance_12.ap.getD j.val 0 : ℤ) -
      (JonesRec.Ore.Check.K811.TwoStepPackedA.balance_12.am.getD j.val 0 : ℤ) = (JonesRec.Ore.Check.K811.A2 12).getD j.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro i hi
  exact h ⟨i, by change i < 121 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source12
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source12.source_binding
