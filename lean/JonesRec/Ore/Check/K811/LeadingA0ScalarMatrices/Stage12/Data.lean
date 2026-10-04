import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Actual
import JonesRec.Ore.Sys.LeadingResidueConstantMatrix
import JonesRec.Ore.Sys.LeadingResidueCompanion
import JonesRec.Ore.Sys.IntegralSourceShift
import Mathlib.Tactic.FinCases
import JonesRec.Ore.Check.K811.LeadingA0Source11Column00.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source11Column01.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source11Column02.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source11Column03.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source11Column04.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source11Column05.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source11Column06.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source11Column07.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source11Column08.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source11Column09.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source11Column10.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source11Column11.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source11Column12.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source11Column13.Actual
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column00
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column01
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column02
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column03
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column04
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column05
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column06
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column07
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column08
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column09
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column10
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column11
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column12
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column13
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Data
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
def sourceOrders : List ℕ := [0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def sourceOrder (t : ℕ) : ℕ := sourceOrders.getD t 0
def sourceValues : List ℚ := [JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column00.value, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column01.value, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column02.value, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column03.value, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column04.value, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column05.value, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column06.value, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column07.value, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column08.value, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column09.value, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column10.value, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column11.value, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column12.value, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column13.value]
def sourceValue (t : ℕ) : ℚ := sourceValues.getD t 0
private theorem source0 : Holds Source.pi 0
    ((shiftPow (2 : ℚ) 11) (Source.rb 0)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column00.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column00.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column00.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 0
    (((polyOfList (JonesRec.Ore.Check.K811.A2 0)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column00.actual_residue] at h
  exact h
private theorem source1 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 11) (Source.rb 1)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column01.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column01.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column01.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 1)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column01.actual_residue] at h
  exact h
private theorem source2 : Holds Source.pi 0
    ((shiftPow (2 : ℚ) 11) (Source.rb 2)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column02.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column02.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column02.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 0
    (((polyOfList (JonesRec.Ore.Check.K811.A2 2)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column02.actual_residue] at h
  exact h
private theorem source3 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 11) (Source.rb 3)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column03.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column03.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column03.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 3)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column03.actual_residue] at h
  exact h
private theorem source4 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 11) (Source.rb 4)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column04.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column04.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column04.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 4)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column04.actual_residue] at h
  exact h
private theorem source5 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 11) (Source.rb 5)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column05.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column05.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column05.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 5)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column05.actual_residue] at h
  exact h
private theorem source6 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 11) (Source.rb 6)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column06.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column06.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column06.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 6)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column06.actual_residue] at h
  exact h
private theorem source7 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 11) (Source.rb 7)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column07.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column07.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column07.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 7)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column07.actual_residue] at h
  exact h
private theorem source8 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 11) (Source.rb 8)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column08.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column08.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column08.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 8)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column08.actual_residue] at h
  exact h
private theorem source9 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 11) (Source.rb 9)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column09.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column09.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column09.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 9)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column09.actual_residue] at h
  exact h
private theorem source10 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 11) (Source.rb 10)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column10.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column10.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column10.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 10)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column10.actual_residue] at h
  exact h
private theorem source11 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 11) (Source.rb 11)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column11.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column11.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column11.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 11)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column11.actual_residue] at h
  exact h
private theorem source12 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 11) (Source.rb 12)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column12.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column12.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column12.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 12)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column12.actual_residue] at h
  exact h
private theorem source13 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 11) (Source.rb 13)) (C JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column13.value) := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source11Column13.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source11Column13.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 13)).comp (C (2 ^ 11 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp, JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step11Column13.actual_residue] at h
  exact h
private theorem sourcesFin (t : Fin 14) : Capped Source.pi 6 (sourceOrder t.val)
    ((shiftPow (2 : ℚ) 11) (Source.rb t.val)) (C (sourceValue t.val)) := by
  fin_cases t
  · have h := capped_of_holds source0 (show 0 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
  · have h := capped_of_holds source1 (show 1 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
  · have h := capped_of_holds source2 (show 0 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
  · have h := capped_of_holds source3 (show 1 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
  · have h := capped_of_holds source4 (show 1 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
  · have h := capped_of_holds source5 (show 1 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
  · have h := capped_of_holds source6 (show 1 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
  · have h := capped_of_holds source7 (show 1 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
  · have h := capped_of_holds source8 (show 1 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
  · have h := capped_of_holds source9 (show 1 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
  · have h := capped_of_holds source10 (show 1 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
  · have h := capped_of_holds source11 (show 1 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
  · have h := capped_of_holds source12 (show 1 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
  · have h := capped_of_holds source13 (show 1 ≤ 6 by decide)
    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h
def sourceBound (t j : Fin 13) : ℕ :=
  if j.val + 1 < 13 then (if t.val = j.val + 1 then sourceOrder 13 else 6) else sourceOrder t.val
def companionScalar (t j : Fin 13) : ℚ :=
  if j.val + 1 < 13 then (if t.val = j.val + 1 then sourceValue 13 else 0) else -sourceValue t.val
theorem companion (t j : Fin 13) : Capped Source.pi 6 (sourceBound t j)
    (((C0poly Source.rb 13).map (shiftPow (2 : ℚ) 11)) t j) (C (companionScalar t j)) := by
  have h := capped_shifted_companion_entry Source.pi 6 13 11 Source.rb (2 : ℚ)
    sourceOrder (fun t => C (sourceValue t))
    (fun t ht => sourcesFin ⟨t, by omega⟩) t j
  unfold sourceBound companionScalar
  split_ifs at h ⊢ <;> simpa only [C_0, C_neg] using h
def bounds : List (List ℕ) := [[6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]]
def bound (i j : Fin 13) : ℕ := (bounds.getD i.val []).getD j.val 0
def values : List (List ℚ) := [[(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1], [(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1], [(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1], [(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1], [(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1], [(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1], [(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1], [(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1], [(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1], [(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1], [(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1], [(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1], [(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1]]
def scalar (i j : Fin 13) : ℚ := (values.getD i.val []).getD j.val 0
def rawScalar (i j : Fin 13) : ℚ :=
  ∑ t : Fin 13, if bound i j = JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Actual.bound i t + sourceBound t j
    then JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Actual.scalar i t * companionScalar t j else 0
theorem previous_bounds : ∀ i t : Fin 13, JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Actual.bound i t ≤ 6 := by decide +kernel
theorem source_bounds : ∀ j t : Fin 13, sourceBound t j ≤ 6 := by decide +kernel
theorem bounds_checked : ∀ i j : Fin 13, bound i j ≤ 6 := by decide +kernel
theorem costs_checked : ∀ i j t : Fin 13, bound i j ≤ JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Actual.bound i t + sourceBound t j := by decide +kernel
theorem actual_entry (i j : Fin 13)
    (hbalance : bound i j < 6 → rawScalar i j = scalar i j) :
    Capped Source.pi 6 (bound i j) ((Phi0 Source.rb 13 (2 : ℚ) 12) i j) (C (scalar i j)) := by
  exact capped_phi0_next_constant_entry Source.pi Source.rb 13 (2 : ℚ) 11 6
    JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Actual.scalar companionScalar (JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Actual.bound i) (fun t => sourceBound t j)
    i j (bound i j) (scalar i j) (JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Actual.actual_matrix i) (fun t => companion t j)
    (previous_bounds i) (source_bounds j) (bounds_checked i j) (costs_checked i j) hbalance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Data
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Data.companion
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Data.costs_checked
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Data.actual_entry
