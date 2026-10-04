import JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueBinding
import JonesRec.Ore.Sys.LeadingResidueCappedMatrix
import JonesRec.Ore.DCurvGlue

set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0InitialRow
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue
namespace Source
noncomputable def rb (i : ℕ) : ℚ[X] := (polyOfList (K811.A2 i)).map (Int.castRingHom ℚ)
noncomputable def pi : ℚ[X] := LeadingA0Source00Column00.QuotientBinding.pi
noncomputable def residue : ℚ[X] := LeadingA0Source00Column00.ResidueBinding.smallResidue
end Source

def bound (j : Fin 13) : ℕ := if j.val = 12 then 1 else 6
noncomputable def leading (j : Fin 13) : ℚ[X] := if j.val = 12 then -Source.residue else 0

theorem actual_companion_row (j : Fin 13) :
    Capped Source.pi 6 (bound j) ((C0poly Source.rb 13) 0 j) (leading j) := by
  by_cases hj : j.val = 12
  · have hs : Holds Source.pi 1 (Source.rb 0) Source.residue :=
      LeadingA0Source00Column00.ResidueBinding.actual_source_holds_small_residue
    have hn := capped_of_holds (LeadingResidue.neg hs) (show 1 ≤ 6 by decide)
    simpa [bound, leading, hj, C0poly] using hn
  · have hlt : j.val + 1 < 13 := by omega
    simp [bound, hj, C0poly, hlt, Capped]

theorem actual_phi0_row (j : Fin 13) :
    Capped Source.pi 6 (bound j) ((Phi0 Source.rb 13 (2 : ℚ) 1) 0 j) (leading j) := by
  have he : Phi0 Source.rb 13 (2 : ℚ) 1 = C0poly Source.rb 13 := by
    simp [Phi0]
  rw [he]
  exact actual_companion_row j

end JonesRec.Ore.Check.K811.LeadingA0InitialRow
#print axioms JonesRec.Ore.Check.K811.LeadingA0InitialRow.actual_companion_row
#print axioms JonesRec.Ore.Check.K811.LeadingA0InitialRow.actual_phi0_row
