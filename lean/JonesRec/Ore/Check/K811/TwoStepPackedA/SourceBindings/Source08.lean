import JonesRec.Ore.Check.K811.TwoStepPackedA.balance_8
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.SignedSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source08
open JonesRec.Ore.Native JonesRec.Ore.DCurv
theorem source_binding : signedNatPoly JonesRec.Ore.Check.K811.TwoStepPackedA.balance_8.ap JonesRec.Ore.Check.K811.TwoStepPackedA.balance_8.am = polyOfList (JonesRec.Ore.Check.K811.A2 8) := by
  have h : ∀ j : Fin 139, (JonesRec.Ore.Check.K811.TwoStepPackedA.balance_8.ap.getD j.val 0 : ℤ) -
      (JonesRec.Ore.Check.K811.TwoStepPackedA.balance_8.am.getD j.val 0 : ℤ) = (JonesRec.Ore.Check.K811.A2 8).getD j.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro i hi
  exact h ⟨i, by change i < 139 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source08
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source08.source_binding
