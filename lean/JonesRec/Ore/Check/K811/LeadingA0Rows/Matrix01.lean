import JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix00
import JonesRec.Ore.Sys.IntegralSourceShift
import JonesRec.Ore.Check.K811.LeadingA0Source00Column01.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source00Column02.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source00Column03.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source00Column04.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source00Column05.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source00Column06.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source00Column07.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source00Column08.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source00Column09.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source00Column10.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source00Column11.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source00Column12.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source00Column13.Actual
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
def sourceOrder (t : ℕ) : ℕ :=
  if t = 0 then 1 else
  if t = 1 then 1 else
  if t = 2 then 1 else
  if t = 3 then 1 else
  if t = 4 then 1 else
  if t = 5 then 1 else
  if t = 6 then 1 else
  if t = 7 then 1 else
  if t = 8 then 1 else
  if t = 9 then 1 else
  if t = 10 then 1 else
  if t = 11 then 0 else
  if t = 12 then 1 else
  if t = 13 then 0 else
  0
noncomputable def sourceLead (t : ℕ) : ℚ[X] :=
  if t = 0 then Source.residue else
  if t = 1 then JonesRec.Ore.Check.K811.LeadingA0Source00Column01.Data.smallResidue else
  if t = 2 then JonesRec.Ore.Check.K811.LeadingA0Source00Column02.Data.smallResidue else
  if t = 3 then JonesRec.Ore.Check.K811.LeadingA0Source00Column03.Data.smallResidue else
  if t = 4 then JonesRec.Ore.Check.K811.LeadingA0Source00Column04.Data.smallResidue else
  if t = 5 then JonesRec.Ore.Check.K811.LeadingA0Source00Column05.Data.smallResidue else
  if t = 6 then JonesRec.Ore.Check.K811.LeadingA0Source00Column06.Data.smallResidue else
  if t = 7 then JonesRec.Ore.Check.K811.LeadingA0Source00Column07.Data.smallResidue else
  if t = 8 then JonesRec.Ore.Check.K811.LeadingA0Source00Column08.Data.smallResidue else
  if t = 9 then JonesRec.Ore.Check.K811.LeadingA0Source00Column09.Data.smallResidue else
  if t = 10 then JonesRec.Ore.Check.K811.LeadingA0Source00Column10.Data.smallResidue else
  if t = 11 then JonesRec.Ore.Check.K811.LeadingA0Source00Column11.Data.smallResidue else
  if t = 12 then JonesRec.Ore.Check.K811.LeadingA0Source00Column12.Data.smallResidue else
  if t = 13 then JonesRec.Ore.Check.K811.LeadingA0Source00Column13.Data.smallResidue else
  (shiftPow (2 : ℚ) 0) (Source.rb t)
private theorem source0 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 0) (Source.rb 0)) Source.residue := by
  change Holds Source.pi 1 ((Source.rb 0).comp (C (2 ^ 0 : ℚ) * X)) Source.residue
  rw [pow_zero, C_1, one_mul, comp_X]
  exact JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueBinding.actual_source_holds_small_residue
private theorem source1 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 0) (Source.rb 1)) JonesRec.Ore.Check.K811.LeadingA0Source00Column01.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source00Column01.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source00Column01.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 1)).comp (C (2 ^ 0 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem source2 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 0) (Source.rb 2)) JonesRec.Ore.Check.K811.LeadingA0Source00Column02.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source00Column02.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source00Column02.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 2)).comp (C (2 ^ 0 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem source3 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 0) (Source.rb 3)) JonesRec.Ore.Check.K811.LeadingA0Source00Column03.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source00Column03.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source00Column03.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 3)).comp (C (2 ^ 0 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem source4 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 0) (Source.rb 4)) JonesRec.Ore.Check.K811.LeadingA0Source00Column04.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source00Column04.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source00Column04.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 4)).comp (C (2 ^ 0 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem source5 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 0) (Source.rb 5)) JonesRec.Ore.Check.K811.LeadingA0Source00Column05.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source00Column05.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source00Column05.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 5)).comp (C (2 ^ 0 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem source6 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 0) (Source.rb 6)) JonesRec.Ore.Check.K811.LeadingA0Source00Column06.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source00Column06.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source00Column06.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 6)).comp (C (2 ^ 0 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem source7 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 0) (Source.rb 7)) JonesRec.Ore.Check.K811.LeadingA0Source00Column07.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source00Column07.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source00Column07.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 7)).comp (C (2 ^ 0 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem source8 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 0) (Source.rb 8)) JonesRec.Ore.Check.K811.LeadingA0Source00Column08.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source00Column08.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source00Column08.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 8)).comp (C (2 ^ 0 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem source9 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 0) (Source.rb 9)) JonesRec.Ore.Check.K811.LeadingA0Source00Column09.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source00Column09.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source00Column09.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 9)).comp (C (2 ^ 0 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem source10 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 0) (Source.rb 10)) JonesRec.Ore.Check.K811.LeadingA0Source00Column10.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source00Column10.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source00Column10.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 10)).comp (C (2 ^ 0 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem source11 : Holds Source.pi 0
    ((shiftPow (2 : ℚ) 0) (Source.rb 11)) JonesRec.Ore.Check.K811.LeadingA0Source00Column11.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source00Column11.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source00Column11.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 0
    (((polyOfList (JonesRec.Ore.Check.K811.A2 11)).comp (C (2 ^ 0 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem source12 : Holds Source.pi 1
    ((shiftPow (2 : ℚ) 0) (Source.rb 12)) JonesRec.Ore.Check.K811.LeadingA0Source00Column12.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source00Column12.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source00Column12.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 1
    (((polyOfList (JonesRec.Ore.Check.K811.A2 12)).comp (C (2 ^ 0 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem source13 : Holds Source.pi 0
    ((shiftPow (2 : ℚ) 0) (Source.rb 13)) JonesRec.Ore.Check.K811.LeadingA0Source00Column13.Data.smallResidue := by
  have h := JonesRec.Ore.Check.K811.LeadingA0Source00Column13.Actual.actual_source_holds
  have hp : JonesRec.Ore.Check.K811.LeadingA0Source00Column13.Data.divisor = Source.pi :=
    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 0
    (((polyOfList (JonesRec.Ore.Check.K811.A2 13)).comp (C (2 ^ 0 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  exact h
private theorem sources (t : ℕ) : Capped Source.pi 6 (sourceOrder t)
    ((shiftPow (2 : ℚ) 0) (Source.rb t)) (sourceLead t) := by
  by_cases h0 : t = 0
  · subst t
    have h := capped_of_holds source0 (show 1 ≤ 6 by decide)
    simpa [sourceOrder, sourceLead] using h
  ·
    by_cases h1 : t = 1
    · subst t
      have h := capped_of_holds source1 (show 1 ≤ 6 by decide)
      simpa [sourceOrder, sourceLead] using h
    ·
      by_cases h2 : t = 2
      · subst t
        have h := capped_of_holds source2 (show 1 ≤ 6 by decide)
        simpa [sourceOrder, sourceLead] using h
      ·
        by_cases h3 : t = 3
        · subst t
          have h := capped_of_holds source3 (show 1 ≤ 6 by decide)
          simpa [sourceOrder, sourceLead] using h
        ·
          by_cases h4 : t = 4
          · subst t
            have h := capped_of_holds source4 (show 1 ≤ 6 by decide)
            simpa [sourceOrder, sourceLead] using h
          ·
            by_cases h5 : t = 5
            · subst t
              have h := capped_of_holds source5 (show 1 ≤ 6 by decide)
              simpa [sourceOrder, sourceLead] using h
            ·
              by_cases h6 : t = 6
              · subst t
                have h := capped_of_holds source6 (show 1 ≤ 6 by decide)
                simpa [sourceOrder, sourceLead] using h
              ·
                by_cases h7 : t = 7
                · subst t
                  have h := capped_of_holds source7 (show 1 ≤ 6 by decide)
                  simpa [sourceOrder, sourceLead] using h
                ·
                  by_cases h8 : t = 8
                  · subst t
                    have h := capped_of_holds source8 (show 1 ≤ 6 by decide)
                    simpa [sourceOrder, sourceLead] using h
                  ·
                    by_cases h9 : t = 9
                    · subst t
                      have h := capped_of_holds source9 (show 1 ≤ 6 by decide)
                      simpa [sourceOrder, sourceLead] using h
                    ·
                      by_cases h10 : t = 10
                      · subst t
                        have h := capped_of_holds source10 (show 1 ≤ 6 by decide)
                        simpa [sourceOrder, sourceLead] using h
                      ·
                        by_cases h11 : t = 11
                        · subst t
                          have h := capped_of_holds source11 (show 0 ≤ 6 by decide)
                          simpa [sourceOrder, sourceLead] using h
                        ·
                          by_cases h12 : t = 12
                          · subst t
                            have h := capped_of_holds source12 (show 1 ≤ 6 by decide)
                            simpa [sourceOrder, sourceLead] using h
                          ·
                            by_cases h13 : t = 13
                            · subst t
                              have h := capped_of_holds source13 (show 0 ≤ 6 by decide)
                              simpa [sourceOrder, sourceLead] using h
                            ·
                              have h := capped_of_holds (LeadingResidue.exact Source.pi ((shiftPow (2 : ℚ) 0) (Source.rb t)) 0) (show 0 ≤ 6 by decide)
                              simpa [sourceOrder, sourceLead, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] using h
def sourceBound (t j : Fin 13) : ℕ :=
  if j.val + 1 < 13 then (if t.val = j.val + 1 then sourceOrder 13 else 6) else sourceOrder t.val
noncomputable def companionLead (t j : Fin 13) : ℚ[X] :=
  if j.val + 1 < 13 then (if t.val = j.val + 1 then sourceLead 13 else 0) else -sourceLead t.val
def bounds : List (List ℕ) := [[6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 1], [0, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 1], [6, 0, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 1], [6, 6, 0, 6, 6, 6, 6, 6, 6, 6, 6, 6, 1], [6, 6, 6, 0, 6, 6, 6, 6, 6, 6, 6, 6, 1], [6, 6, 6, 6, 0, 6, 6, 6, 6, 6, 6, 6, 1], [6, 6, 6, 6, 6, 0, 6, 6, 6, 6, 6, 6, 1], [6, 6, 6, 6, 6, 6, 0, 6, 6, 6, 6, 6, 1], [6, 6, 6, 6, 6, 6, 6, 0, 6, 6, 6, 6, 1], [6, 6, 6, 6, 6, 6, 6, 6, 0, 6, 6, 6, 1], [6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 6, 6, 1], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 6, 0], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 0, 1]]
def bound (i j : Fin 13) : ℕ := (bounds.getD i.val []).getD j.val 0
noncomputable def leading (i j : Fin 13) : ℚ[X] :=
  ∑ t : Fin 13, if bound i j = JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix00.bound i t + sourceBound t j
    then JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix00.leading i t * companionLead t j else 0
theorem actual_matrix (i j : Fin 13) :
    Capped Source.pi 6 (bound i j) ((Phi0 Source.rb 13 (2 : ℚ) 1) i j) (leading i j) := by
  have hB (t : Fin 13) : Capped Source.pi 6 (sourceBound t j)
      (((C0poly Source.rb 13).map (shiftPow (2 : ℚ) 0)) t j) (companionLead t j) := by
    exact capped_shifted_companion_entry Source.pi 6 13 0 Source.rb (2 : ℚ)
      sourceOrder sourceLead (fun t _ => sources t) t j
  have hv : ∀ i t : Fin 13, JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix00.bound i t ≤ 6 := by decide +kernel
  have hw : ∀ j t : Fin 13, sourceBound t j ≤ 6 := by decide +kernel
  have hb : ∀ i j : Fin 13, bound i j ≤ 6 := by decide +kernel
  have hc : ∀ i j t : Fin 13, bound i j ≤ JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix00.bound i t + sourceBound t j := by decide +kernel
  exact capped_phi0_next_entry Source.pi Source.rb 13 (2 : ℚ) 0 6
    JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix00.leading companionLead
    (JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix00.bound i) (fun t => sourceBound t j) i j (bound i j)
    (JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix00.actual_matrix i) hB (hv i) (hw j) (hb i j) (hc i j)
end JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01
#print axioms JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01.actual_matrix
