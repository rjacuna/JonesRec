import JonesRec.Ore.Check.K811.LeadingA0SecondRow
import JonesRec.Ore.Check.K811.LeadingA0Source02Column11.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source02Column12.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source02Column13.Actual
import JonesRec.Ore.Sys.LeadingResidueCompanion
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ThirdRow
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue LeadingA0InitialRow

noncomputable def sourceLead (t : ℕ) : ℚ[X] :=
  if t = 11 then LeadingA0Source02Column11.Data.smallResidue
  else if t = 12 then LeadingA0Source02Column12.Data.smallResidue
  else if t = 13 then LeadingA0Source02Column13.Data.smallResidue
  else (shiftPow (2 : ℚ) 2) (Source.rb t)

private theorem active_source11 : Holds Source.pi 0
    ((shiftPow (2 : ℚ) 2) (Source.rb 11)) LeadingA0Source02Column11.Data.smallResidue := by
  have h := LeadingA0Source02Column11.Actual.actual_source_holds
  have hp : LeadingA0Source02Column11.Data.divisor = Source.pi :=
    LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 0
    (((polyOfList (K811.A2 11)).comp (C (2 ^ 2 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem active_source12 : Holds Source.pi 0
    ((shiftPow (2 : ℚ) 2) (Source.rb 12)) LeadingA0Source02Column12.Data.smallResidue := by
  have h := LeadingA0Source02Column12.Actual.actual_source_holds
  have hp : LeadingA0Source02Column12.Data.divisor = Source.pi :=
    LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 0
    (((polyOfList (K811.A2 12)).comp (C (2 ^ 2 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem active_source13 : Holds Source.pi 0
    ((shiftPow (2 : ℚ) 2) (Source.rb 13)) LeadingA0Source02Column13.Data.smallResidue := by
  have h := LeadingA0Source02Column13.Actual.actual_source_holds
  have hp : LeadingA0Source02Column13.Data.divisor = Source.pi :=
    LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 0
    (((polyOfList (K811.A2 13)).comp (C (2 ^ 2 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h

private theorem sources (t : ℕ) : Capped Source.pi 6 0
    ((shiftPow (2 : ℚ) 2) (Source.rb t)) (sourceLead t) := by
  apply capped_of_holds _ (by decide)
  by_cases h11 : t = 11
  · simpa [sourceLead, h11] using active_source11
  · by_cases h12 : t = 12
    · simpa [sourceLead, h11, h12] using active_source12
    · by_cases h13 : t = 13
      · simpa [sourceLead, h11, h12, h13] using active_source13
      · simpa [sourceLead, h11, h12, h13] using
          (LeadingResidue.exact Source.pi ((shiftPow (2 : ℚ) 2) (Source.rb t)) 0)

def sourceBound (t j : Fin 13) : ℕ :=
  if j.val + 1 < 13 then (if t.val = j.val + 1 then 0 else 6) else 0
noncomputable def companionLead (t j : Fin 13) : ℚ[X] :=
  if j.val + 1 < 13 then (if t.val = j.val + 1 then sourceLead 13 else 0)
  else -sourceLead t.val

def bound (j : Fin 13) : ℕ := if 10 ≤ j.val then 1 else 6
noncomputable def leading (j : Fin 13) : ℚ[X] :=
  ∑ t : Fin 13, if bound j = LeadingA0SecondRow.bound t + sourceBound t j
    then LeadingA0SecondRow.leading t * companionLead t j else 0

theorem actual_phi0_three_row (j : Fin 13) :
    Capped Source.pi 6 (bound j) ((Phi0 Source.rb 13 (2 : ℚ) 3) 0 j) (leading j) := by
  have hB (t : Fin 13) : Capped Source.pi 6 (sourceBound t j)
      (((C0poly Source.rb 13).map (shiftPow (2 : ℚ) 2)) t j) (companionLead t j) := by
    exact capped_shifted_companion_entry Source.pi 6 13 2 Source.rb (2 : ℚ)
      (fun _ => 0) sourceLead (fun t _ => sources t) t j
  have hv : ∀ t : Fin 13, LeadingA0SecondRow.bound t ≤ 6 := by decide +kernel
  have hw : ∀ j t : Fin 13, sourceBound t j ≤ 6 := by decide +kernel
  have hb : ∀ j : Fin 13, bound j ≤ 6 := by decide +kernel
  have hc : ∀ j t : Fin 13, bound j ≤ LeadingA0SecondRow.bound t + sourceBound t j := by decide +kernel
  exact capped_phi0_next_entry Source.pi Source.rb 13 (2 : ℚ) 2 6
    (fun _ t => LeadingA0SecondRow.leading t) companionLead
    LeadingA0SecondRow.bound (fun t => sourceBound t j) 0 j (bound j)
    LeadingA0SecondRow.actual_phi0_two_row hB hv (hw j) (hb j) (hc j)

end JonesRec.Ore.Check.K811.LeadingA0ThirdRow
#print axioms JonesRec.Ore.Check.K811.LeadingA0ThirdRow.actual_phi0_three_row
