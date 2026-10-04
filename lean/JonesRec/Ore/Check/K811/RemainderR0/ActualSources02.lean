import JonesRec.Ore.Check.K811.RemainderR0.Source00
import JonesRec.Ore.Sys.QuotientShiftBinding
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source02
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row00
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row01
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row02
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row03
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row04
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row05
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row06
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row07
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row08
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row09
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row10
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row11
import JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row12
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.RemainderR0.ActualSources02
open JonesRec.Ore.Native JonesRec.Ore.Sys
open Polynomial JonesRec.Ore.DCurv
noncomputable abbrev rb (i : ℕ) := (polyOfList (JonesRec.Ore.Check.K811.Rl i)).map (Int.castRingHom ℚ)
theorem all_sources : ∀ i ≤ 12, phiM JonesRec.Ore.Check.K811.RemainderR0.Source00.M ((JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source02.cs).getD i []) = Ideal.Quotient.mk _ ((rb i).comp (C ((2 : ℚ)^2) * X)) := by
  have h : ∀ i : Fin 13, phiM JonesRec.Ore.Check.K811.RemainderR0.Source00.M ((JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source02.cs).getD i.val []) = Ideal.Quotient.mk _ ((rb i.val).comp (C ((2 : ℚ)^2) * X)) := by
    intro i
    fin_cases i
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row00.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row00.cs = Ideal.Quotient.mk _ ((rb 0).comp (C ((2 : ℚ)^2) * X))
      have h := phiM_of_shifted_integer_source JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row00.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row00.cs (JonesRec.Ore.Check.K811.Rl 0) ((2 : ℤ)^2) JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row00.actual_source_quotient_binding
      simp only [Int.cast_pow, Int.cast_ofNat] at h
      exact h
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row01.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row01.cs = Ideal.Quotient.mk _ ((rb 1).comp (C ((2 : ℚ)^2) * X))
      have h := phiM_of_shifted_integer_source JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row01.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row01.cs (JonesRec.Ore.Check.K811.Rl 1) ((2 : ℤ)^2) JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row01.actual_source_quotient_binding
      simp only [Int.cast_pow, Int.cast_ofNat] at h
      exact h
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row02.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row02.cs = Ideal.Quotient.mk _ ((rb 2).comp (C ((2 : ℚ)^2) * X))
      have h := phiM_of_shifted_integer_source JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row02.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row02.cs (JonesRec.Ore.Check.K811.Rl 2) ((2 : ℤ)^2) JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row02.actual_source_quotient_binding
      simp only [Int.cast_pow, Int.cast_ofNat] at h
      exact h
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row03.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row03.cs = Ideal.Quotient.mk _ ((rb 3).comp (C ((2 : ℚ)^2) * X))
      have h := phiM_of_shifted_integer_source JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row03.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row03.cs (JonesRec.Ore.Check.K811.Rl 3) ((2 : ℤ)^2) JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row03.actual_source_quotient_binding
      simp only [Int.cast_pow, Int.cast_ofNat] at h
      exact h
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row04.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row04.cs = Ideal.Quotient.mk _ ((rb 4).comp (C ((2 : ℚ)^2) * X))
      have h := phiM_of_shifted_integer_source JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row04.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row04.cs (JonesRec.Ore.Check.K811.Rl 4) ((2 : ℤ)^2) JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row04.actual_source_quotient_binding
      simp only [Int.cast_pow, Int.cast_ofNat] at h
      exact h
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row05.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row05.cs = Ideal.Quotient.mk _ ((rb 5).comp (C ((2 : ℚ)^2) * X))
      have h := phiM_of_shifted_integer_source JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row05.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row05.cs (JonesRec.Ore.Check.K811.Rl 5) ((2 : ℤ)^2) JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row05.actual_source_quotient_binding
      simp only [Int.cast_pow, Int.cast_ofNat] at h
      exact h
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row06.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row06.cs = Ideal.Quotient.mk _ ((rb 6).comp (C ((2 : ℚ)^2) * X))
      have h := phiM_of_shifted_integer_source JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row06.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row06.cs (JonesRec.Ore.Check.K811.Rl 6) ((2 : ℤ)^2) JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row06.actual_source_quotient_binding
      simp only [Int.cast_pow, Int.cast_ofNat] at h
      exact h
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row07.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row07.cs = Ideal.Quotient.mk _ ((rb 7).comp (C ((2 : ℚ)^2) * X))
      have h := phiM_of_shifted_integer_source JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row07.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row07.cs (JonesRec.Ore.Check.K811.Rl 7) ((2 : ℤ)^2) JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row07.actual_source_quotient_binding
      simp only [Int.cast_pow, Int.cast_ofNat] at h
      exact h
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row08.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row08.cs = Ideal.Quotient.mk _ ((rb 8).comp (C ((2 : ℚ)^2) * X))
      have h := phiM_of_shifted_integer_source JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row08.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row08.cs (JonesRec.Ore.Check.K811.Rl 8) ((2 : ℤ)^2) JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row08.actual_source_quotient_binding
      simp only [Int.cast_pow, Int.cast_ofNat] at h
      exact h
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row09.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row09.cs = Ideal.Quotient.mk _ ((rb 9).comp (C ((2 : ℚ)^2) * X))
      have h := phiM_of_shifted_integer_source JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row09.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row09.cs (JonesRec.Ore.Check.K811.Rl 9) ((2 : ℤ)^2) JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row09.actual_source_quotient_binding
      simp only [Int.cast_pow, Int.cast_ofNat] at h
      exact h
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row10.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row10.cs = Ideal.Quotient.mk _ ((rb 10).comp (C ((2 : ℚ)^2) * X))
      have h := phiM_of_shifted_integer_source JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row10.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row10.cs (JonesRec.Ore.Check.K811.Rl 10) ((2 : ℤ)^2) JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row10.actual_source_quotient_binding
      simp only [Int.cast_pow, Int.cast_ofNat] at h
      exact h
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row11.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row11.cs = Ideal.Quotient.mk _ ((rb 11).comp (C ((2 : ℚ)^2) * X))
      have h := phiM_of_shifted_integer_source JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row11.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row11.cs (JonesRec.Ore.Check.K811.Rl 11) ((2 : ℤ)^2) JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row11.actual_source_quotient_binding
      simp only [Int.cast_pow, Int.cast_ofNat] at h
      exact h
    · change phiM JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row12.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row12.cs = Ideal.Quotient.mk _ ((rb 12).comp (C ((2 : ℚ)^2) * X))
      have h := phiM_of_shifted_integer_source JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row12.M JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row12.cs (JonesRec.Ore.Check.K811.Rl 12) ((2 : ℤ)^2) JonesRec.Ore.Check.K811.RemainderR0.SourceStep02Row12.actual_source_quotient_binding
      simp only [Int.cast_pow, Int.cast_ofNat] at h
      exact h
  intro i hi
  exact h ⟨i, by omega⟩
end JonesRec.Ore.Check.K811.RemainderR0.ActualSources02
#print axioms JonesRec.Ore.Check.K811.RemainderR0.ActualSources02.all_sources
