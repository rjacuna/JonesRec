import JonesRec.SkeinUV.SharedAttachment
import JonesRec.SkeinUV.PeripheralTopology

/-! Constructor-level correspondence with Lê's insertion/slide setup.
The source AST contract in gen/check_le_construction.py binds these formulas
to the current constructors. General PL/attachment topology stays in the
adopted literature. No particular p,m or computed U/V matrix occurs here. -/
namespace JonesRec.SkeinUV.LeConstruction
open SharedGeometry SlideBasis
noncomputable section

/-- The original closed curve has the u arc followed by the reverse v arc. -/
def initial (u v : List SharedGeometry.Point) := u++v.reverse

/-- Radial transport commutes with linear subdivision of polygon edges. -/
theorem radial_subdivision (d s : ℚ) (a b : SharedGeometry.Point) :
    SharedGeometry.radial d
      ((1-s)*a.1+s*b.1,(1-s)*a.2.1+s*b.2.1,(1-s)*a.2.2+s*b.2.2)=
      ((1-s)*(SharedGeometry.radial d a).1+s*(SharedGeometry.radial d b).1,
       (1-s)*(SharedGeometry.radial d a).2.1+s*(SharedGeometry.radial d b).2.1,
       (1-s)*(SharedGeometry.radial d a).2.2+s*(SharedGeometry.radial d b).2.2) := by
  ext  <;> simp only [SharedGeometry.radial]  <;> ring

/-- Exactly the number of interior vertices emitted by range(1,4*abs(turns)). -/
theorem helix_vertices (p : Peripheral) (slope : ℤ) :
    (p.helix slope).length=4*(slope-p.initialLinking).natAbs-1 := by
  simp [Peripheral.helix,Peripheral.turns]

theorem helix_corrects_slope (p : Peripheral) (slope : ℤ) :
    p.initialLinking+p.turns slope=slope := by
  simp [Peripheral.turns]

/-- The production radial boundary determines the meridional patch constants. -/
theorem collar_endpoints (d : ℚ) :
    SharedGeometry.radial d (1,1,0)=(1+2*d,1,d/2)  ∧
    SharedGeometry.radial d (1,1,1)=(1+2*d,1,1-d/2) := by
  constructor  <;> ext  <;> simp [SharedGeometry.radial]  <;> ring

namespace Basis

def left (i : ℕ) := (1:ℝ)/4-offset i
def right (i : ℕ) := (23:ℝ)/4+offset i
def bottom (i : ℕ) := (1:ℝ)/4-offset i
def top (i : ℕ) := (7:ℝ)/4+offset i

theorem vertex_box (i : ℕ) (k : Fin 4) :
    left i ≤ (vertex i k).1  ∧  (vertex i k).1 ≤ right i  ∧
    bottom i ≤ (vertex i k).2.1  ∧  (vertex i k).2.1 ≤ top i := by
  have h := (offset_bounds i).1
  fin_cases k <;> norm_num [vertex,left,right,bottom,top]
  all_goals repeat' constructor
  all_goals linarith

theorem point_box (i : ℕ) (k : Fin 4) (s : ℝ) (hs : 0 ≤ s  ∧  s ≤ 1) :
    left i ≤ (point i k s).1  ∧  (point i k s).1 ≤ right i  ∧
    bottom i ≤ (point i k s).2.1  ∧  (point i k s).2.1 ≤ top i := by
  have a := vertex_box i k
  have b := vertex_box i (next k)
  have hx := convex_bounds _ _ _ _ s ⟨a.1,a.2.1⟩ ⟨b.1,b.2.1⟩ hs
  have hy := convex_bounds _ _ _ _ s ⟨a.2.2.1,a.2.2.2⟩ ⟨b.2.2.1,b.2.2.2⟩ hs
  exact ⟨hx.1,hx.2,hy.1,hy.2⟩

theorem point_boundary (i : ℕ) (k : Fin 4) (s : ℝ) :
    (point i k s).1=left i ∨ (point i k s).1=right i ∨
    (point i k s).2.1=bottom i ∨ (point i k s).2.1=top i := by
  fin_cases k  <;> norm_num [point,next,vertex,left,right,bottom,top]  <;> ring_nf  <;> simp

/-- Both punctures lie strictly inside every emitted basis rectangle. -/
theorem surrounds_punctures (i : ℕ) (x : ℝ) (hx : x=1 ∨ x=5) :
    left i < x  ∧  x < right i  ∧  bottom i < 1  ∧  1 < top i := by
  have h := (offset_bounds i).1
  rcases hx with rfl|rfl
  all_goals dsimp [left,right,bottom,top]
  all_goals repeat' constructor
  all_goals linarith

/-- Distinct basis rectangles are disjoint for every pair of indices. -/
theorem disjoint_copies {i j : ℕ} (hij : i < j) : Disjoint (copy i) (copy j) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨ki,si,hsi0,hsi1,rfl⟩ ⟨kj,sj,hsj0,hsj1,he⟩
  have bounds := point_box i ki si ⟨hsi0,hsi1⟩
  have boundary := point_boundary j kj sj
  rw [he] at boundary
  have h := offset_strict hij
  dsimp [left,right,bottom,top] at bounds boundary
  rcases boundary with h0|h0|h0|h0  <;> linarith

end Basis
end
end JonesRec.SkeinUV.LeConstruction
#print axioms JonesRec.SkeinUV.LeConstruction.radial_subdivision
#print axioms JonesRec.SkeinUV.LeConstruction.helix_vertices
#print axioms JonesRec.SkeinUV.LeConstruction.Basis.surrounds_punctures
#print axioms JonesRec.SkeinUV.LeConstruction.Basis.disjoint_copies
