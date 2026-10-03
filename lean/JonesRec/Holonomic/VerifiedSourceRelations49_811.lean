import JonesRec.Holonomic.VerifiedSourceRelations811
import JonesRec.Holonomic.LowerSymmetryFourSource811

/-! Lift four independently proved original coupled symmetry rows into the
literal1319 source layout. Profiles remain arbitrary; no transport is assumed. -/
namespace JonesRec.Holonomic.VerifiedSourceRelations49_811
open ActualMomentSource811 VerifiedSourceRelations811 LowerSymmetryFourSource811
open scoped Matrix BigOperators
noncomputable section

def lowerCoupledSlot (i : Fin 174) : Fin 1319 :=
  Fin.natAdd 1068 (Fin.castAdd 77 i)

theorem lower_coupled_readout (frame future : Profile) (n : ℕ) (i : Fin 174) :
    source1319 frame future n (lowerCoupledSlot i) =
      ThirdCoupledSource811.actualCoupled174 v n 0 i := by
  simp only [source1319,lowerCoupledSlot,Fin.append_right,Fin.append_left]

def symmetryRows4 (n : ℕ) (r : Fin 4) : Fin 1319 → Scalar :=
  ∑ i : Fin 174, originalCoupledRow v (v^n) r i • Pi.single (lowerCoupledSlot i) 1

theorem actual_symmetry_row (frame future : Profile) (n : ℕ) (r : Fin 4) :
    dotProduct (symmetryRows4 n r) (source1319 frame future n)=0 := by
  classical
  letI := TerminalFirstFormalSource811.parameter_generic
  rw [symmetryRows4,sum_dotProduct]
  simp only [smul_dotProduct,single_dotProduct,one_mul,smul_eq_mul,lower_coupled_readout]
  exact actual_coupled_relations v n r

def relations49 (n : ℕ) : Matrix (Fin 49) (Fin 1319) Scalar :=
  Fin.append (relations45 n) (symmetryRows4 n)

set_option maxRecDepth 4096 in
/-- All49 rows vanish on the actual full source at every natural color,
including zero; every zero is derived from defining finite-source identities. -/
theorem actual_source_relations49 (frame future : Profile) (n : ℕ) :
    relations49 n *ᵥ source1319 frame future n=0 := by
  funext r
  refine Fin.addCases
    (motive := fun i => (relations49 n *ᵥ source1319 frame future n) i=0)
    (fun i : Fin 45 => ?_) (fun i : Fin 4 => ?_) r
  · simp only [Matrix.mulVec,relations49,Fin.append_left]
    exact congrFun (actual_source_relations45 frame future n) i
  · simp only [Matrix.mulVec,relations49,Fin.append_right]
    exact actual_symmetry_row frame future n i

#print axioms lower_coupled_readout
#print axioms actual_symmetry_row
#print axioms actual_source_relations49
end
end JonesRec.Holonomic.VerifiedSourceRelations49_811
