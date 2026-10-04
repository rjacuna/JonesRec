import JonesRec.Ore.Check.K811.LeadingA0Source11Column11.Data
import JonesRec.Ore.Sys.SignedShiftedSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Source11Column11.SourceBinding
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys
theorem actual_source_scaled : signedNatPoly Quotient.ap Quotient.am =
    C Data.sourceScale * (polyOfList (JonesRec.Ore.Check.K811.A2 11)).comp (C (2 ^ 11 : ℤ) * X) := by
  have h : ∀ i : Fin 127, (Quotient.ap.getD i.val 0 : ℤ) - (Quotient.am.getD i.val 0 : ℤ) =
      Data.sourceScale * ((JonesRec.Ore.Check.K811.A2 11).getD i.val 0 * (2 ^ 11 : ℤ) ^ i.val) := by decide +kernel
  apply signedNatPoly_eq_scaled_shifted_source
  intro i hi
  exact h ⟨i, by change i < 127 at hi; exact hi⟩
theorem mapped_source : (signedNatPoly Quotient.ap Quotient.am).map (Int.castRingHom ℚ) =
    C (Data.dp ^ 1 * Data.da) * Data.F := by
  rw [actual_source_scaled, Polynomial.map_mul, Polynomial.map_C]
  change C (Data.sourceScale : ℚ) * Data.F = _
  have hs : (Data.sourceScale : ℚ) = Data.dp ^ 1 * Data.da := by norm_num [Data.sourceScale, Data.dp, Data.da]
  rw [hs]
end JonesRec.Ore.Check.K811.LeadingA0Source11Column11.SourceBinding
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source11Column11.SourceBinding.actual_source_scaled
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source11Column11.SourceBinding.mapped_source
