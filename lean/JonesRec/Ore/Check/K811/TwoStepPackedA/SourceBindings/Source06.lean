import JonesRec.Ore.Check.K811.TwoStepPackedA.balance_6
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.SignedSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source06
open JonesRec.Ore.Native JonesRec.Ore.DCurv
theorem source_binding : signedNatPoly JonesRec.Ore.Check.K811.TwoStepPackedA.balance_6.ap JonesRec.Ore.Check.K811.TwoStepPackedA.balance_6.am = polyOfList (JonesRec.Ore.Check.K811.A2 6) := by
  have h : ∀ j : Fin 145, (JonesRec.Ore.Check.K811.TwoStepPackedA.balance_6.ap.getD j.val 0 : ℤ) -
      (JonesRec.Ore.Check.K811.TwoStepPackedA.balance_6.am.getD j.val 0 : ℤ) = (JonesRec.Ore.Check.K811.A2 6).getD j.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro i hi
  exact h ⟨i, by change i < 145 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source06
#print axioms JonesRec.Ore.Check.K811.TwoStepPackedA.SourceBindings.Source06.source_binding
