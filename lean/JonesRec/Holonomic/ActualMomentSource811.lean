import JonesRec.Holonomic.LowerFirstFormalMoments811

/-! Actual finite moment source in the solver's five-block layout.
The frame/future coefficient profiles are parameters, with no transport,
vanishing or annihilation proposition attached to them. Independent lower
source relations hold for every choice of those profiles. -/
namespace JonesRec.Holonomic.ActualMomentSource811
open scoped Matrix BigOperators
noncomputable section
abbrev Scalar := RatFunc ℚ
abbrev v : Scalar := LowerFirstFormalMoments811.v
abbrev Profile := ℕ → Matrix (Fin 12) (Fin 174) Scalar

def frameMoments12 (frame : Profile) (n : ℕ) (r : Fin 12) : Scalar :=
  ∑ k3 ∈ Finset.range (n+1),
    dotProduct (frame n r) (ThirdCoupledSource811.actualCoupled174 v n k3) /
      ((v^k3)^2-(1/2 : Scalar))^2

def futureMoments12 (future : Profile) (n : ℕ) (r : Fin 12) : Scalar :=
  ∑ k3 ∈ Finset.range (n+1),
    dotProduct (future n r) (ThirdCoupledSource811.actualCoupled174 v n k3) /
      ((v^k3)^2-v^2*(v^n)^2)

def main1068 (frame future : Profile) (n : ℕ) : Fin 1068 → Scalar :=
  Fin.append (LowerFirstFormalMoments811.ordinaryMoments1044 n)
    (Fin.append (frameMoments12 frame n) (futureMoments12 future n))

def bornShape (n k2 : ℕ) : Fin 5 → Scalar :=
  let N := v^n
  let Y := (v^k2)^2
  let p := 1/(v^4*N^2)
  let s := 1/v^2
  ![1,Y,1/(Y-p),1/(Y-s),1/(Y-s)^2]

def bornMoments55 (n : ℕ) (r : Fin 55) : Scalar :=
  let ij : Fin 5 × Fin 11 := finProdFinEquiv.symm r
  ∑ k2 ∈ Finset.range (n+1),
    bornShape n k2 ij.1 * ThirdEndpointSource811.born3Source v n k2 ij.2

/-- Original [1068,174,55,11,11] order, including genuine births/endpoints. -/
def source1319 (frame future : Profile) (n : ℕ) : Fin 1319 → Scalar :=
  Fin.append (main1068 frame future n)
    (Fin.append (ThirdCoupledSource811.actualCoupled174 v n 0)
      (Fin.append (bornMoments55 n)
        (Fin.append (ThirdEndpointSource811.born3Source v n 0)
          (ThirdEndpointSource811.born3Source v n n))))

def ordinarySlot (b : Fin 6) (a : Fin 8) (t : Fin 4) : Fin 1319 :=
  Fin.castAdd 251 (Fin.castAdd 24
    ((finProdFinEquiv : Fin 6 × Fin 174 ≃ Fin 1044)
      (b,LowerFirstMomentRelations811.lowerSlot a t)))

def lowerSlot (a : Fin 8) (t : Fin 4) : Fin 1319 :=
  Fin.natAdd 1068 (Fin.castAdd 77 (LowerFirstMomentRelations811.lowerSlot a t))

theorem physical_readout (frame future : Profile) (n : ℕ) :
    source1319 frame future n 0 =
      ∑ k3 ∈ Finset.range (n+1),
        ThirdCoupledSource811.actualCoupled174 v n k3 0 := by
  exact LowerFirstFormalMoments811.physical_readout n

theorem ordinary_readout (frame future : Profile) (n : ℕ)
    (b : Fin 6) (a : Fin 8) (t : Fin 4) :
    source1319 frame future n (ordinarySlot b a t)=
      LowerFirstFormalMoments811.ordinaryMoments1044 n
        ((finProdFinEquiv : Fin 6 × Fin 174 ≃ Fin 1044)
          (b,LowerFirstMomentRelations811.lowerSlot a t)) := by
  simp only [source1319,main1068,ordinarySlot,Fin.append_left]

theorem lower_readout (frame future : Profile) (n : ℕ) (a : Fin 8) (t : Fin 4) :
    source1319 frame future n (lowerSlot a t)=
      ThirdCoupledSource811.actualCoupled174 v n 0
        (LowerFirstMomentRelations811.lowerSlot a t) := by
  simp only [source1319,lowerSlot,Fin.append_right,Fin.append_left]

theorem ordinary_self_child (frame future : Profile) (n : ℕ) (b : Fin 6) (t : Fin 4) :
    source1319 frame future n (ordinarySlot b 5 t)=
      LowerFirstSource811.childCoefficient v (v^n)*
        source1319 frame future n (ordinarySlot b 7 t) := by
  rw [ordinary_readout,ordinary_readout]
  exact LowerFirstFormalMoments811.actual_ordinary_self_child n b t

theorem lower_self_child (frame future : Profile) (n : ℕ) (t : Fin 4) :
    source1319 frame future n (lowerSlot 5 t)=
      LowerFirstSource811.childCoefficient v (v^n)*
        source1319 frame future n (lowerSlot 7 t) := by
  rw [lower_readout,lower_readout]
  exact LowerFirstFormalMoments811.actual_lower_self_child n t

/-- A literal sparse coefficient row, with no zero proposition in its data. -/
def relationRow (n : ℕ) (self child : Fin 1319) : Fin 1319 → Scalar :=
  Pi.single self 1 - Pi.single child (LowerFirstSource811.childCoefficient v (v^n))

theorem relation_row_readout (n : ℕ) (self child : Fin 1319) (x : Fin 1319 → Scalar) :
    dotProduct (relationRow n self child) x =
      x self-LowerFirstSource811.childCoefficient v (v^n)*x child := by
  classical
  simp [relationRow,sub_dotProduct,single_dotProduct]

def lowerRelations28 (n : ℕ) : Matrix (Fin 28) (Fin 1319) Scalar :=
  Fin.append
    (fun r : Fin 24 =>
      let bt : Fin 6 × Fin 4 := finProdFinEquiv.symm r
      relationRow n (ordinarySlot bt.1 5 bt.2) (ordinarySlot bt.1 7 bt.2))
    (fun t : Fin 4 => relationRow n (lowerSlot 5 t) (lowerSlot 7 t))

set_option maxRecDepth 4096 in
/-- Twenty-eight independently proved rows in the original full source
layout, ready for coefficient closure. Holds at every natural index. -/
theorem actual_lower_relations (frame future : Profile) (n : ℕ) :
    lowerRelations28 n *ᵥ source1319 frame future n = 0 := by
  funext r
  refine Fin.addCases
    (motive := fun i => (lowerRelations28 n *ᵥ source1319 frame future n) i=0)
    (fun i : Fin 24 => ?_) (fun t : Fin 4 => ?_) r
  · simp only [Matrix.mulVec,lowerRelations28,Fin.append_left,
      relation_row_readout]
    exact sub_eq_zero.mpr (ordinary_self_child frame future n _ _)
  · simp only [Matrix.mulVec,lowerRelations28,Fin.append_right,
      relation_row_readout]
    exact sub_eq_zero.mpr (lower_self_child frame future n t)

#print axioms physical_readout
#print axioms ordinary_readout
#print axioms lower_readout
#print axioms ordinary_self_child
#print axioms lower_self_child
#print axioms relation_row_readout
#print axioms actual_lower_relations
end
end JonesRec.Holonomic.ActualMomentSource811
