import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-! The literal rectangular cross-section used by `le_geometry.crosssection`.
The circle-to-perimeter identification acts on all points, not a vertex list. -/
namespace JonesRec.SkeinUV.CylinderBoundary
noncomputable section
abbrev Circle := AddCircle (6 : ℝ)
local instance : Fact (0 < (6 : ℝ)) := ⟨by norm_num⟩

def sectionMap (s : ℝ) : ℝ × ℝ :=
  if s ≤ 2 then (s,1) else if s ≤ 3 then (2,3-s)
  else if s ≤ 5 then (5-s,0) else (0,s-5)

def perimeter : Set (ℝ × ℝ) := {p | 0≤p.1 ∧ p.1≤2 ∧ 0≤p.2 ∧ p.2≤1 ∧
  (p.1=0 ∨ p.1=2 ∨ p.2=0 ∨ p.2=1)}
abbrev Perimeter := ↥perimeter

theorem sectionMap_continuous : Continuous sectionMap := by
  have h5 : Continuous (fun s : ℝ => if s≤5 then (5-s, (0:ℝ)) else (0,s-5)) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      (by intro x hx; change x=5 at hx; subst x; norm_num)
  have h3 : Continuous (fun s : ℝ => if s≤3 then ((2:ℝ),3-s)
      else if s≤5 then (5-s,0) else (0,s-5)) :=
    Continuous.if_le (by fun_prop) h5 continuous_id continuous_const
      (by intro x hx; change x=3 at hx; subst x; norm_num)
  exact Continuous.if_le (by fun_prop) h3 continuous_id continuous_const
    (by intro x hx; change x=2 at hx; subst x; norm_num)

theorem sectionMap_mem {s : ℝ} (hs : s∈Set.Ico (0:ℝ) 6) : sectionMap s∈perimeter := by
  unfold sectionMap perimeter
  split_ifs <;> dsimp <;> grind

/-- The inverse arclength parameter, with the top-left corner represented by zero. -/
def parameter (p : ℝ × ℝ) : ℝ :=
  if p.2=1 then p.1 else if p.1=2 then 3-p.2
  else if p.2=0 then 5-p.1 else 5+p.2

theorem parameter_sectionMap {s : ℝ} (hs : s∈Set.Ico (0:ℝ) 6) :
    parameter (sectionMap s)=s := by
  obtain ⟨h0,h6⟩ := hs
  unfold sectionMap
  split_ifs <;> unfold parameter <;> dsimp <;> split_ifs <;> grind

theorem parameter_mem (p : Perimeter) : parameter p.val∈Set.Ico (0:ℝ) 6 := by
  obtain ⟨h0,h2,k0,k1,hb⟩ := p.property
  unfold parameter
  split_ifs <;> constructor <;> grind

theorem sectionMap_parameter (p : Perimeter) : sectionMap (parameter p.val)=p.val := by
  obtain ⟨h0,h2,k0,k1,hb⟩ := p.property
  unfold parameter sectionMap
  split_ifs <;> apply Prod.ext <;> dsimp <;> grind

def circleMap (s : Circle) : ℝ × ℝ := AddCircle.liftIco 6 0 sectionMap s

theorem circleMap_continuous : Continuous circleMap :=
  AddCircle.liftIco_zero_continuous (by norm_num [sectionMap]) sectionMap_continuous.continuousOn

theorem circleMap_mem (s : Circle) : circleMap s∈perimeter :=
  sectionMap_mem (by simpa using (AddCircle.equivIco 6 0 s).property)

def toPerimeter (s : Circle) : Perimeter := ⟨circleMap s,circleMap_mem s⟩

theorem toPerimeter_bijective : Function.Bijective toPerimeter := by
  constructor
  · intro s t h
    have hval := congrArg Subtype.val h
    have hparam := congrArg parameter hval
    have hs : ((AddCircle.equivIco 6 0 s):ℝ)∈Set.Ico (0:ℝ) 6 := by simpa using (AddCircle.equivIco 6 0 s).property
    have ht : ((AddCircle.equivIco 6 0 t):ℝ)∈Set.Ico (0:ℝ) 6 := by simpa using (AddCircle.equivIco 6 0 t).property
    change parameter (sectionMap (AddCircle.equivIco 6 0 s)) =
      parameter (sectionMap (AddCircle.equivIco 6 0 t)) at hparam
    rw [parameter_sectionMap hs,parameter_sectionMap ht] at hparam
    exact (AddCircle.equivIco 6 0).injective (Subtype.ext hparam)
  · intro p
    refine ⟨(parameter p.val : Circle),?_⟩
    apply Subtype.ext
    change AddCircle.liftIco 6 0 sectionMap ↑(parameter p.val)=p.val
    rw [AddCircle.liftIco_zero_coe_apply (parameter_mem p),sectionMap_parameter]

/-- Exact homeomorphism from the period-six circle to the rectangular perimeter. -/
def crosssection : Circle ≃ₜ Perimeter :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toPerimeter toPerimeter_bijective)
    (circleMap_continuous.subtype_mk _)

/-- The requested transport Φ(x,[s])=(x,crosssection(s)). -/
def transport : (ℝ × Circle) ≃ₜ (ℝ × Perimeter) :=
  (Homeomorph.refl ℝ).prodCongr crosssection

@[simp] theorem transport_apply (x : ℝ) (s : Circle) :
    transport (x,s)=(x,toPerimeter s) := rfl

/-- Consequently transport preserves the whole marked pair, not just sampled points. -/
theorem transport_pair (D A : Set (ℝ × Circle)) (h : A⊆D) :
    transport '' A ⊆ transport '' D := Set.image_mono h

end
end JonesRec.SkeinUV.CylinderBoundary
#print axioms JonesRec.SkeinUV.CylinderBoundary.crosssection
#print axioms JonesRec.SkeinUV.CylinderBoundary.transport
