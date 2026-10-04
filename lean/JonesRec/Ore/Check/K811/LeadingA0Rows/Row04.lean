import JonesRec.Ore.Check.K811.LeadingA0ThirdRow
import JonesRec.Ore.Sys.LeadingResidueCompanion
import JonesRec.Ore.Sys.IntegralSourceShift
import JonesRec.Ore.Check.K811.LeadingA0Source03Column10.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source03Column11.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Actual
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Rows.Row04
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
def sourceOrder (t : ℕ) : ℕ :=
  if t = 10 then 0 else
  if t = 11 then 0 else
  if t = 12 then 0 else
  if t = 13 then 0 else
  0
noncomputable def sourceLead (t : ℕ) : ℚ[X] :=
  if t = 10 then JonesRec.Ore.Check.K811.LeadingA0Source03Column10.Data.smallResidue else
  if t = 11 then JonesRec.Ore.Check.K811.LeadingA0Source03Column11.Data.smallResidue else
  if t = 12 then JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Data.smallResidue else
  if t = 13 then JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Data.smallResidue else
  (shiftPow (2 : ℚ) 3) (Source.rb t)
private theorem active_source10 : Holds Source.pi 0
    ((shiftPow (2 : ℚ) 3) (Source.rb 10)) JonesRec.Ore.Check.K811.LeadingA0Source03Column10.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source03Column10.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source03Column10.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 0
    (((polyOfList (JonesRec.Ore.Check.K811.A2 10)).comp (C (2 ^ 3 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem active_source11 : Holds Source.pi 0
    ((shiftPow (2 : ℚ) 3) (Source.rb 11)) JonesRec.Ore.Check.K811.LeadingA0Source03Column11.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source03Column11.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source03Column11.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 0
    (((polyOfList (JonesRec.Ore.Check.K811.A2 11)).comp (C (2 ^ 3 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem active_source12 : Holds Source.pi 0
    ((shiftPow (2 : ℚ) 3) (Source.rb 12)) JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 0
    (((polyOfList (JonesRec.Ore.Check.K811.A2 12)).comp (C (2 ^ 3 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem active_source13 : Holds Source.pi 0
    ((shiftPow (2 : ℚ) 3) (Source.rb 13)) JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 0
    (((polyOfList (JonesRec.Ore.Check.K811.A2 13)).comp (C (2 ^ 3 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem sources (t : ℕ) : Capped Source.pi 6 (sourceOrder t)
    ((shiftPow (2 : ℚ) 3) (Source.rb t)) (sourceLead t) := by
  by_cases h10 : t = 10
  · subst t
    have h := capped_of_holds active_source10 (show 0 ≤ 6 by decide)
    simpa [sourceOrder, sourceLead] using h
  ·
    by_cases h11 : t = 11
    · subst t
      have h := capped_of_holds active_source11 (show 0 ≤ 6 by decide)
      simpa [sourceOrder, sourceLead] using h
    ·
      by_cases h12 : t = 12
      · subst t
        have h := capped_of_holds active_source12 (show 0 ≤ 6 by decide)
        simpa [sourceOrder, sourceLead] using h
      ·
        by_cases h13 : t = 13
        · subst t
          have h := capped_of_holds active_source13 (show 0 ≤ 6 by decide)
          simpa [sourceOrder, sourceLead] using h
        ·
          have h := capped_of_holds (LeadingResidue.exact Source.pi ((shiftPow (2 : ℚ) 3) (Source.rb t)) 0) (show 0 ≤ 6 by decide)
          simpa [sourceOrder, sourceLead, h10, h11, h12, h13] using h
def sourceBound (t j : Fin 13) : ℕ :=
  if j.val + 1 < 13 then (if t.val = j.val + 1 then sourceOrder 13 else 6) else sourceOrder t.val
noncomputable def companionLead (t j : Fin 13) : ℚ[X] :=
  if j.val + 1 < 13 then (if t.val = j.val + 1 then sourceLead 13 else 0) else -sourceLead t.val
def bounds : List ℕ := [6, 6, 6, 6, 6, 6, 6, 6, 6, 1, 1, 1, 1]
def bound (j : Fin 13) : ℕ := bounds.getD j.val 0
noncomputable def leading (j : Fin 13) : ℚ[X] :=
  ∑ t : Fin 13, if bound j = JonesRec.Ore.Check.K811.LeadingA0ThirdRow.bound t + sourceBound t j
    then JonesRec.Ore.Check.K811.LeadingA0ThirdRow.leading t * companionLead t j else 0
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (bound j) ((Phi0 Source.rb 13 (2 : ℚ) 4) 0 j) (leading j) := by
  have hB (t : Fin 13) : Capped Source.pi 6 (sourceBound t j)
      (((C0poly Source.rb 13).map (shiftPow (2 : ℚ) 3)) t j) (companionLead t j) := by
    exact capped_shifted_companion_entry Source.pi 6 13 3 Source.rb (2 : ℚ)
      sourceOrder sourceLead (fun t _ => sources t) t j
  have hv : ∀ t : Fin 13, JonesRec.Ore.Check.K811.LeadingA0ThirdRow.bound t ≤ 6 := by decide +kernel
  have hw : ∀ j t : Fin 13, sourceBound t j ≤ 6 := by decide +kernel
  have hb : ∀ j : Fin 13, bound j ≤ 6 := by decide +kernel
  have hc : ∀ j t : Fin 13, bound j ≤ JonesRec.Ore.Check.K811.LeadingA0ThirdRow.bound t + sourceBound t j := by decide +kernel
  exact capped_phi0_next_entry Source.pi Source.rb 13 (2 : ℚ) 3 6
    (fun _ t => JonesRec.Ore.Check.K811.LeadingA0ThirdRow.leading t) companionLead
    JonesRec.Ore.Check.K811.LeadingA0ThirdRow.bound (fun t => sourceBound t j) 0 j (bound j)
    JonesRec.Ore.Check.K811.LeadingA0ThirdRow.actual_phi0_three_row hB hv (hw j) (hb j) (hc j)
end JonesRec.Ore.Check.K811.LeadingA0Rows.Row04
#print axioms JonesRec.Ore.Check.K811.LeadingA0Rows.Row04.actual_row
