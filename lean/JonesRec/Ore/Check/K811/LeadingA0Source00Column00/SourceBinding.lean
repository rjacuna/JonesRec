import JonesRec.Ore.Check.K811.LeadingA0Source00Column00.Quotient
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.SignedSourceBinding

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace JonesRec.Ore.Check.K811.LeadingA0Source00Column00.SourceBinding
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv

theorem actual_source_scaled : signedNatPoly Quotient.ap Quotient.am =
    C (8192 : ℤ) * polyOfList (JonesRec.Ore.Check.K811.A2 0) := by
  have h : ∀ i : Fin 139, (Quotient.ap.getD i.val 0 : ℤ) -
      (Quotient.am.getD i.val 0 : ℤ) =
      ((JonesRec.Ore.Check.K811.A2 0).map (fun z => (8192 : ℤ) * z)).getD i.val 0 :=
    by decide +kernel
  have hs : signedNatPoly Quotient.ap Quotient.am =
      polyOfList ((JonesRec.Ore.Check.K811.A2 0).map (fun z => (8192 : ℤ) * z)) := by
    apply signedNatPoly_eq_source
    intro i hi
    exact h ⟨i, by change i < 139 at hi; exact hi⟩
  rw [hs]
  ext i
  rw [coeff_polyOfList, Polynomial.coeff_C_mul, coeff_polyOfList]
  have hm := List.getD_map (l := JonesRec.Ore.Check.K811.A2 0) (d := (0 : ℤ))
    (n := i) (fun z => (8192 : ℤ) * z)
  simpa only [mul_zero] using hm

end JonesRec.Ore.Check.K811.LeadingA0Source00Column00.SourceBinding
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source00Column00.SourceBinding.actual_source_scaled
