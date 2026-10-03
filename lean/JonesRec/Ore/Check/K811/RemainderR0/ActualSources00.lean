import JonesRec.Ore.Sys.QuotientShiftBinding
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source00
import JonesRec.Ore.Check.K811.RemainderR0.Source00
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row01
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row02
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row03
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row04
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row05
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row06
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row07
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row08
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row09
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row10
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row11
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row12
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.RemainderR0.ActualSources00
open JonesRec.Ore.Native JonesRec.Ore.Sys
open Polynomial JonesRec.Ore.DCurv
noncomputable abbrev rb (i : ℕ) := (polyOfList (JonesRec.Ore.Check.K811.Rl i)).map (Int.castRingHom ℚ)
theorem all_sources : ∀ i ≤ 12, phiM JonesRec.Ore.Check.K811.RemainderR0.Source00.M ((JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source00.cs).getD i []) = Ideal.Quotient.mk _ ((rb i).comp (C ((2 : ℚ)^0) * X)) := by
  have h : ∀ i : Fin 13, phiM JonesRec.Ore.Check.K811.RemainderR0.Source00.M ((JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source00.cs).getD i.val []) = Ideal.Quotient.mk _ ((rb i.val).comp (C ((2 : ℚ)^0) * X)) := by
    intro i
    fin_cases i
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.Source00.M JonesRec.Ore.Check.K811.RemainderR0.Source00.cs = Ideal.Quotient.mk _ ((rb 0).comp (C ((2 : ℚ)^0) * X))
      simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using JonesRec.Ore.Check.K811.RemainderR0.Source00.actual_source_quotient_binding
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row01.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row01.cs = Ideal.Quotient.mk _ ((rb 1).comp (C ((2 : ℚ)^0) * X))
      simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row01.actual_source_quotient_binding
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row02.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row02.cs = Ideal.Quotient.mk _ ((rb 2).comp (C ((2 : ℚ)^0) * X))
      simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row02.actual_source_quotient_binding
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row03.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row03.cs = Ideal.Quotient.mk _ ((rb 3).comp (C ((2 : ℚ)^0) * X))
      simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row03.actual_source_quotient_binding
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row04.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row04.cs = Ideal.Quotient.mk _ ((rb 4).comp (C ((2 : ℚ)^0) * X))
      simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row04.actual_source_quotient_binding
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row05.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row05.cs = Ideal.Quotient.mk _ ((rb 5).comp (C ((2 : ℚ)^0) * X))
      simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row05.actual_source_quotient_binding
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row06.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row06.cs = Ideal.Quotient.mk _ ((rb 6).comp (C ((2 : ℚ)^0) * X))
      simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row06.actual_source_quotient_binding
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row07.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row07.cs = Ideal.Quotient.mk _ ((rb 7).comp (C ((2 : ℚ)^0) * X))
      simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row07.actual_source_quotient_binding
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row08.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row08.cs = Ideal.Quotient.mk _ ((rb 8).comp (C ((2 : ℚ)^0) * X))
      simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row08.actual_source_quotient_binding
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row09.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row09.cs = Ideal.Quotient.mk _ ((rb 9).comp (C ((2 : ℚ)^0) * X))
      simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row09.actual_source_quotient_binding
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row10.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row10.cs = Ideal.Quotient.mk _ ((rb 10).comp (C ((2 : ℚ)^0) * X))
      simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row10.actual_source_quotient_binding
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row11.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row11.cs = Ideal.Quotient.mk _ ((rb 11).comp (C ((2 : ℚ)^0) * X))
      simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row11.actual_source_quotient_binding
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row12.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row12.cs = Ideal.Quotient.mk _ ((rb 12).comp (C ((2 : ℚ)^0) * X))
      simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using JonesRec.Ore.Check.K811.RemainderR0.SourceStep00Row12.actual_source_quotient_binding
  intro i hi
  exact h ⟨i, by omega⟩
end JonesRec.Ore.Check.K811.RemainderR0.ActualSources00
#print axioms JonesRec.Ore.Check.K811.RemainderR0.ActualSources00.all_sources
