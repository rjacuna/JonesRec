import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic

/-! The affine coordinate changes in `punctured_fusion.compile_morse`.
The homotopy consists of homeomorphisms and preserves both puncture lines
as sets. The small per-vertex perturbation is a separate operation. -/
namespace JonesRec.SkeinUV.ProjectionShear

abbrev Space := ℝ × ℝ × ℝ

def forward (horizontal height heightY : ℝ) (p : Space) : Space :=
  (p.1+horizontal*(p.2.1-1),p.2.1,p.2.2+height*p.1+heightY*(p.2.1-1))

def backward (horizontal height heightY : ℝ) (p : Space) : Space :=
  (p.1-horizontal*(p.2.1-1),p.2.1,
    p.2.2-height*(p.1-horizontal*(p.2.1-1))-heightY*(p.2.1-1))

@[simp] theorem backward_forward (h k l : ℝ) (p : Space) :
    backward h k l (forward h k l p)=p := by
  rcases p with ⟨x,y,z⟩
  simp [forward,backward]
  <;> ring

@[simp] theorem forward_backward (h k l : ℝ) (p : Space) :
    forward h k l (backward h k l p)=p := by
  rcases p with ⟨x,y,z⟩
  simp [forward,backward]
  <;> ring

def homeomorph (h k l : ℝ) : Space ≃ₜ Space where
  toFun := forward h k l
  invFun := backward h k l
  left_inv := backward_forward h k l
  right_inv := forward_backward h k l
  continuous_toFun := by unfold forward; fun_prop
  continuous_invFun := by unfold backward; fun_prop

/-- Continuous ambient isotopy from the identity to the production shear. -/
def isotopy (h k l t : ℝ) : Space ≃ₜ Space := homeomorph (t*h) (t*k) (t*l)

@[simp] theorem isotopy_zero (h k l : ℝ) (p : Space) : isotopy h k l 0 p=p := by
  simp [isotopy,homeomorph,forward]

@[simp] theorem isotopy_one (h k l : ℝ) (p : Space) : isotopy h k l 1 p=forward h k l p := by
  simp [isotopy,homeomorph]

theorem isotopy_continuous (h k l : ℝ) :
    Continuous (fun tp : ℝ × Space => isotopy h k l tp.1 tp.2) := by
  change Continuous (fun tp : ℝ × Space => forward (tp.1*h) (tp.1*k) (tp.1*l) tp.2)
  unfold forward
  fun_prop

theorem inverse_isotopy_continuous (h k l : ℝ) :
    Continuous (fun tp : ℝ × Space => (isotopy h k l tp.1).symm tp.2) := by
  change Continuous (fun tp : ℝ × Space => backward (tp.1*h) (tp.1*k) (tp.1*l) tp.2)
  unfold backward
  fun_prop

def onPuncture (x : ℝ) (p : Space) : Prop := p.1=x ∧ p.2.1=1

@[simp] theorem puncture_preserved (h k l x : ℝ) (p : Space) :
    onPuncture x (forward h k l p) ↔ onPuncture x p := by
  simp only [onPuncture,forward]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨by simpa [hy] using hx,hy⟩
  · rintro ⟨hx,hy⟩
    simp [hx,hy]

/-- All times preserve the complement of the two fixed vertical strands.
This includes nonzero height shears: the lines are preserved setwise. -/
theorem complement_preserved (h k l t : ℝ) (p : Space) :
    (¬onPuncture 1 (isotopy h k l t p) ∧ ¬onPuncture 5 (isotopy h k l t p)) ↔
    (¬onPuncture 1 p ∧ ¬onPuncture 5 p) := by
  change (¬onPuncture 1 (forward _ _ _ p) ∧ ¬onPuncture 5 (forward _ _ _ p)) ↔ _
  simp

/-- Coordinate identification for the Euclidean polygon-motion model. -/
def euclideanCoordinates : EuclideanSpace ℝ (Fin 3) ≃ₜ Space where
  toFun := fun p => (p 0,p 1,p 2)
  invFun := fun p => WithLp.toLp 2 ![p.1,p.2.1,p.2.2]
  left_inv := by intro p; ext i; fin_cases i <;> rfl
  right_inv := by intro p; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def euclideanIsotopy (h k l t : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  euclideanCoordinates.trans ((isotopy h k l t).trans euclideanCoordinates.symm)

theorem euclideanIsotopy_continuous (h k l : ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => euclideanIsotopy h k l p.1 p.2) := by
  exact euclideanCoordinates.symm.continuous.comp ((isotopy_continuous h k l).comp
    (continuous_fst.prodMk (euclideanCoordinates.continuous.comp continuous_snd)))

@[simp] theorem euclideanIsotopy_zero (h k l : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    euclideanIsotopy h k l 0 p=p := by simp [euclideanIsotopy]

end JonesRec.SkeinUV.ProjectionShear
#print axioms JonesRec.SkeinUV.ProjectionShear.isotopy_continuous
#print axioms JonesRec.SkeinUV.ProjectionShear.inverse_isotopy_continuous
#print axioms JonesRec.SkeinUV.ProjectionShear.complement_preserved

#print axioms JonesRec.SkeinUV.ProjectionShear.euclideanIsotopy_continuous
