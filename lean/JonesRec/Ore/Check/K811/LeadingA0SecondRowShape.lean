import JonesRec.Ore.Check.K811.LeadingA0InitialRow
namespace JonesRec.Ore.Check.K811.LeadingA0SecondRowShape
open Polynomial JonesRec.Ore.DCurv LeadingA0InitialRow

theorem actual_phi0_two_entry (j : Fin 13) :
    (Phi0 Source.rb 13 (2 : ℚ) 2) 0 j =
      -Source.rb 0 * ((C0poly Source.rb 13).map (shiftPoly (2 : ℚ))) 12 j := by
  have h1 : Phi0 Source.rb 13 (2 : ℚ) 1 = C0poly Source.rb 13 := by simp [Phi0]
  rw [Phi0, h1, Matrix.mul_apply]
  rw [Finset.sum_eq_single (12 : Fin 13)]
  · simp [C0poly]
  · intro b _ hb
    have hne : b.val ≠ 12 := by
      intro h
      apply hb
      exact Fin.ext h
    have hlt : b.val + 1 < 13 := by omega
    simp [C0poly, hlt]
  · simp

end JonesRec.Ore.Check.K811.LeadingA0SecondRowShape
#print axioms JonesRec.Ore.Check.K811.LeadingA0SecondRowShape.actual_phi0_two_entry
