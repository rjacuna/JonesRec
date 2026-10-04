import JonesRec.Ore.Check.K811.LeadingA0InitialRow
import JonesRec.Ore.Sys.LeadingResidueCompanion
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix00
open Polynomial JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow

def bound (i j : Fin 13) : ℕ := if i = j then 0 else 6
noncomputable def leading (i j : Fin 13) : ℚ[X] := if i = j then 1 else 0

theorem actual_matrix (i j : Fin 13) :
    Capped Source.pi 6 (bound i j) ((Phi0 Source.rb 13 (2 : ℚ) 0) i j) (leading i j) := by
  by_cases hij : i = j
  · subst j
    have h := capped_of_holds (LeadingResidue.exact Source.pi (1 : ℚ[X]) 0)
      (show 0 ≤ 6 by decide)
    simpa [bound, leading, Phi0, Matrix.one_apply] using h
  · simp [bound, hij, Phi0, Capped]

end JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix00
#print axioms JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix00.actual_matrix
