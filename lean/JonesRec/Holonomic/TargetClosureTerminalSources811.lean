import JonesRec.Holonomic.VerifiedSourceRelations811
import JonesRec.Holonomic.BornDiagonalPhysical811

/-! Actual terminal source relations for the target closure. These identities
follow from the defining finite sources, independently of any annihilator. -/
namespace JonesRec.Holonomic.TargetClosureTerminalSources811
open ActualMomentSource811 VerifiedSourceRelations811
open scoped Matrix BigOperators
noncomputable section

def incidentRow (n : ℕ) (i : Fin 11) : Fin 1319 → Scalar :=
  Pi.single (bornUpperSlot i) 1 -
    ∑ a : Fin 8,
      SecondSourceTerminalSource811.terminalIncidentMatrix v (v^n) i a •
        Pi.single (bornUpperSlot (SecondSourceTerminalSource811.keptIncident a)) 1

/-- Includes the three redundant incident coordinates; selected coordinates
give tautological zero rows. Both cases have the same actual source proof. -/
theorem actual_incident_row (frame future : Profile) (n : ℕ) (i : Fin 11) :
    dotProduct (incidentRow n i) (source1319 frame future n) = 0 := by
  classical
  letI := TerminalFirstFormalSource811.parameter_generic
  rw [incidentRow,sub_dotProduct,sum_dotProduct]
  simp only [single_dotProduct,one_mul,smul_dotProduct,smul_eq_mul,born_upper_readout]
  exact sub_eq_zero.mpr (BornDiagonalPhysical811.actual_upper_recovery v n i)

def terminalRows (n : ℕ) : Matrix (Fin 13) (Fin 1319) Scalar :=
  Fin.append (incidentRow n) (bornUpperRows2 n)

set_option maxRecDepth 4096 in
theorem actual_terminal_rows (frame future : Profile) (n : ℕ) :
    terminalRows n *ᵥ source1319 frame future n = 0 := by
  funext r
  refine Fin.addCases
    (motive := fun i => (terminalRows n *ᵥ source1319 frame future n) i = 0)
    (fun i : Fin 11 => ?_) (fun i : Fin 2 => ?_) r
  · simp only [Matrix.mulVec,terminalRows,Fin.append_left]
    exact actual_incident_row frame future n i
  · simp only [Matrix.mulVec,terminalRows,Fin.append_right]
    exact actual_born_upper_row frame future n i

#print axioms actual_incident_row
#print axioms actual_terminal_rows
end
end JonesRec.Holonomic.TargetClosureTerminalSources811
