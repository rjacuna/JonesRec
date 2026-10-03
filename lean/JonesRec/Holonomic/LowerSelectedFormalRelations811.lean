import JonesRec.Holonomic.LowerSelectedSymmetry811
import JonesRec.Holonomic.ActualMomentSource811

/-! Fourteen independently proved symmetry relations in the full original
actual finite moment source, at the formal8_11 parameter. -/
namespace JonesRec.Holonomic.LowerSelectedFormalRelations811
open scoped Matrix BigOperators
noncomputable section
open ActualMomentSource811

def quotientSlot (r : Fin 130) : Fin 1319 :=
  Fin.natAdd 1068 (Fin.castAdd 77 (Fin.castAdd 44 r))

theorem quotient_readout (frame future : Profile) (n : ℕ) (r : Fin 130) :
    source1319 frame future n (quotientSlot r)=
      ThirdCoupledSource811.actualQuotient130 v n 0 r := by
  simp only [source1319,quotientSlot,ThirdCoupledSource811.actualCoupled174,
    Fin.append_right,Fin.append_left]

def symmetryRow (r : Fin 14) : Fin 1319 → Scalar :=
  Pi.single (quotientSlot (LowerSelectedSymmetry811.leftCoordinate r)) 1-
    Pi.single (quotientSlot (LowerSelectedSymmetry811.rightCoordinate r)) 1

theorem actual_symmetry_row (frame future : Profile) (n : ℕ) (r : Fin 14) :
    dotProduct (symmetryRow r) (source1319 frame future n)=0 := by
  classical
  letI := TerminalFirstFormalSource811.parameter_generic
  simp only [symmetryRow,sub_dotProduct,single_dotProduct,one_mul,quotient_readout]
  exact sub_eq_zero.mpr (LowerSelectedSymmetry811.actual_selected_pairs v n r)

theorem actual_symmetry_relations (frame future : Profile) (n : ℕ) :
    (symmetryRow : Matrix (Fin 14) (Fin 1319) Scalar) *ᵥ source1319 frame future n=0 := by
  funext r
  exact actual_symmetry_row frame future n r

#print axioms quotient_readout
#print axioms actual_symmetry_row
#print axioms actual_symmetry_relations
end
end JonesRec.Holonomic.LowerSelectedFormalRelations811
