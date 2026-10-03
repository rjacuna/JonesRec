import JonesRec.Holonomic.LowerSelectedFormalRelations811
import JonesRec.Holonomic.BornLowerSelf811
import JonesRec.Holonomic.BornUpperConstraints811

/-! Independently proved finite-source rows in the original1319 layout.
The resulting matrix is a subset of the eventual source certificate; no
claim of complete color closure or raw-target inclusion is made. -/
namespace JonesRec.Holonomic.VerifiedSourceRelations811
open ActualMomentSource811
open scoped Matrix BigOperators
noncomputable section

def bornLowerSlot (i : Fin 11) : Fin 1319 :=
  Fin.natAdd 1068 (Fin.natAdd 174 (Fin.natAdd 55 (Fin.castAdd 11 i)))

theorem born_lower_readout (frame future : Profile) (n : ℕ) (i : Fin 11) :
    source1319 frame future n (bornLowerSlot i)=ThirdEndpointSource811.born3Source v n 0 i := by
  simp only [source1319,bornLowerSlot,Fin.append_right,Fin.append_left]

def bornLowerRow (n : ℕ) : Fin 1319 → Scalar :=
  relationRow n (bornLowerSlot 6) (bornLowerSlot 10)

theorem actual_born_lower_row (frame future : Profile) (n : ℕ) :
    dotProduct (bornLowerRow n) (source1319 frame future n)=0 := by
  letI := TerminalFirstFormalSource811.parameter_generic
  rw [bornLowerRow,relation_row_readout,born_lower_readout,born_lower_readout]
  exact sub_eq_zero.mpr (BornLowerSelf811.actual_born_lower_self_child v n)

def relations43 (n : ℕ) : Matrix (Fin 43) (Fin 1319) Scalar :=
  Fin.append (lowerRelations28 n)
    (Fin.append LowerSelectedFormalRelations811.symmetryRow (fun _ : Fin 1 => bornLowerRow n))

set_option maxRecDepth 4096 in
/-- Every row follows from defining finite sources, at every natural color,
independently of the retained frame/future profiles. -/
theorem actual_source_relations (frame future : Profile) (n : ℕ) :
    relations43 n *ᵥ source1319 frame future n=0 := by
  funext r
  refine Fin.addCases
    (motive := fun i => (relations43 n *ᵥ source1319 frame future n) i=0)
    (fun i : Fin 28 => ?_) (fun i : Fin 15 => ?_) r
  · simp only [Matrix.mulVec,relations43,Fin.append_left]
    exact congrFun (ActualMomentSource811.actual_lower_relations frame future n) i
  · refine Fin.addCases
      (motive := fun j =>
        (relations43 n *ᵥ source1319 frame future n) (Fin.natAdd 28 j)=0)
      (fun j : Fin 14 => ?_) (fun j : Fin 1 => ?_) i
    · simp only [Matrix.mulVec,relations43,Fin.append_right,Fin.append_left]
      exact LowerSelectedFormalRelations811.actual_symmetry_row frame future n j
    · simp only [Matrix.mulVec,relations43,Fin.append_right]
      exact actual_born_lower_row frame future n

def bornUpperSlot (i : Fin 11) : Fin 1319 :=
  Fin.natAdd 1068 (Fin.natAdd 174 (Fin.natAdd 55 (Fin.natAdd 11 i)))

theorem born_upper_readout (frame future : Profile) (n : ℕ) (i : Fin 11) :
    source1319 frame future n (bornUpperSlot i)=ThirdEndpointSource811.born3Source v n n i := by
  simp only [source1319,bornUpperSlot,Fin.append_right]

def bornUpperRows2 (n : ℕ) (r : Fin 2) : Fin 1319 → Scalar :=
  ∑ a : Fin 8, TerminalFirstRecipes811.scalarConstraint2x8 v (v^n) r a •
    Pi.single (bornUpperSlot (SecondSourceTerminalSource811.keptIncident a)) 1

theorem actual_born_upper_row (frame future : Profile) (n : ℕ) (r : Fin 2) :
    dotProduct (bornUpperRows2 n r) (source1319 frame future n)=0 := by
  classical
  letI := TerminalFirstFormalSource811.parameter_generic
  rw [bornUpperRows2,sum_dotProduct]
  simp only [smul_dotProduct,single_dotProduct,one_mul,smul_eq_mul,born_upper_readout]
  exact BornUpperConstraints811.actual_upper_constraints v
    TerminalFirstFormalSource811.parameter_transcendental n r

def relations45 (n : ℕ) : Matrix (Fin 45) (Fin 1319) Scalar :=
  Fin.append (relations43 n) (bornUpperRows2 n)

set_option maxRecDepth 4096 in
/-- The full currently verified collection, retaining both born endpoints. -/
theorem actual_source_relations45 (frame future : Profile) (n : ℕ) :
    relations45 n *ᵥ source1319 frame future n=0 := by
  funext r
  refine Fin.addCases
    (motive := fun i => (relations45 n *ᵥ source1319 frame future n) i=0)
    (fun i : Fin 43 => ?_) (fun i : Fin 2 => ?_) r
  · simp only [Matrix.mulVec,relations45,Fin.append_left]
    exact congrFun (actual_source_relations frame future n) i
  · simp only [Matrix.mulVec,relations45,Fin.append_right]
    exact actual_born_upper_row frame future n i

#print axioms born_lower_readout
#print axioms actual_born_lower_row
#print axioms actual_source_relations
#print axioms born_upper_readout
#print axioms actual_born_upper_row
#print axioms actual_source_relations45
end
end JonesRec.Holonomic.VerifiedSourceRelations811
