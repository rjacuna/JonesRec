import JonesRec.Ore.Check.K811.LeadingA0SecondRowShape
import JonesRec.Ore.Check.K811.LeadingA0Source01Column12.Actual
import JonesRec.Ore.Check.K811.LeadingA0Source01Column13.Actual
import JonesRec.Ore.Sys.IntegralSourceShift
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0SecondRow
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue LeadingA0InitialRow

private theorem source12 : Holds Source.pi 0
    (shiftPoly (2 : ℚ) (Source.rb 12)) LeadingA0Source01Column12.Data.smallResidue := by
  have h := LeadingA0Source01Column12.Actual.actual_source_holds
  have hp : LeadingA0Source01Column12.Data.divisor = Source.pi :=
    LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 0
    (((polyOfList (K811.A2 12)).comp (C (2 ^ 1 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  simpa only [pow_one, Source.rb] using h

private theorem source13 : Holds Source.pi 0
    (shiftPoly (2 : ℚ) (Source.rb 13)) LeadingA0Source01Column13.Data.smallResidue := by
  have h := LeadingA0Source01Column13.Actual.actual_source_holds
  have hp : LeadingA0Source01Column13.Data.divisor = Source.pi :=
    LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm
  change Holds _ 0
    (((polyOfList (K811.A2 13)).comp (C (2 ^ 1 : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h
  rw [mapped_integral_source_shift, hp] at h
  simpa only [pow_one, Source.rb] using h

def bound (j : Fin 13) : ℕ := if 11 ≤ j.val then 1 else 6
noncomputable def leading (j : Fin 13) : ℚ[X] :=
  if j.val = 11 then -Source.residue * LeadingA0Source01Column13.Data.smallResidue
  else if j.val = 12 then Source.residue * LeadingA0Source01Column12.Data.smallResidue
  else 0

theorem actual_phi0_two_row (j : Fin 13) :
    Capped Source.pi 6 (bound j) ((Phi0 Source.rb 13 (2 : ℚ) 2) 0 j) (leading j) := by
  have hs : Holds Source.pi 1 (Source.rb 0) Source.residue :=
    LeadingA0Source00Column00.ResidueBinding.actual_source_holds_small_residue
  rw [LeadingA0SecondRowShape.actual_phi0_two_entry]
  by_cases hj11 : j.val = 11
  · have h := capped_of_holds (LeadingResidue.mul (LeadingResidue.neg hs) source13)
      (show 1 + 0 ≤ 6 by decide)
    simpa [bound, leading, hj11, C0poly, Matrix.map_apply] using h
  · by_cases hj12 : j.val = 12
    · have h := capped_of_holds (LeadingResidue.mul (LeadingResidue.neg hs)
          (LeadingResidue.neg source12)) (show 1 + 0 ≤ 6 by decide)
      simpa [bound, leading, hj11, hj12, C0poly, Matrix.map_apply] using h
    · have hlt : j.val + 1 < 13 := by omega
      have hne : (12 : ℕ) ≠ j.val + 1 := by omega
      have hb : ¬11 ≤ j.val := by omega
      simp [bound, hb, C0poly, Matrix.map_apply, hlt, hne, Capped]

end JonesRec.Ore.Check.K811.LeadingA0SecondRow
#print axioms JonesRec.Ore.Check.K811.LeadingA0SecondRow.actual_phi0_two_row
