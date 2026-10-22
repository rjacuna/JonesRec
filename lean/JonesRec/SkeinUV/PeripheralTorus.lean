import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Algebra

/-! Classification of graph sections on a parametrized torus. The longitudinal
coordinate is unchanged by the explicit ambient torus isotopy below.

This does not establish that a production polygon is such a section, supply
a collar of the original knot, extend the motion into its complement, or
identify the framing. Those are separate geometric obligations. -/
namespace JonesRec.SkeinUV.PeripheralTorus
noncomputable section

abbrev Circle := AddCircle (1 : ℝ)
abbrev Torus := Circle × Circle
abbrev I := unitInterval
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Longitude has coefficient one; `slope` is the meridian coefficient. -/
def graph (slope : ℤ) (wiggle : C(Circle,ℝ)) : C(Circle,Torus) where
  toFun θ := (θ,slope • θ + (wiggle θ : Circle))
  continuous_toFun := by fun_prop

/-- The canonical curve representing longitude + slope * meridian. -/
def standard (slope : ℤ) : C(Circle,Torus) := graph slope 0

@[simp] theorem graph_first (slope : ℤ) (wiggle : C(Circle,ℝ)) (θ : Circle) :
    (graph slope wiggle θ).1=θ := rfl

theorem graph_embedding (slope : ℤ) (wiggle : C(Circle,ℝ)) :
    Topology.IsEmbedding (graph slope wiggle) :=
  ((graph slope wiggle).continuous.isClosedEmbedding
    (fun _ _ h => congrArg Prod.fst h)).isEmbedding

/-- A shear of the torus, with the inverse supplied explicitly. -/
def shear (wiggle : C(Circle,ℝ)) (t : ℝ) : Torus ≃ₜ Torus where
  toFun p := (p.1,p.2-((t*wiggle p.1 : ℝ) : Circle))
  invFun p := (p.1,p.2+((t*wiggle p.1 : ℝ) : Circle))
  left_inv := by intro p; ext <;> simp
  right_inv := by intro p; ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem shear_zero (wiggle : C(Circle,ℝ)) (p : Torus) : shear wiggle 0 p=p := by
  ext <;> simp [shear]

@[simp] theorem shear_one_graph (slope : ℤ) (wiggle : C(Circle,ℝ)) (θ : Circle) :
    shear wiggle 1 (graph slope wiggle θ)=standard slope θ := by
  ext <;> simp [shear,graph,standard]

theorem shear_joint_continuous (wiggle : C(Circle,ℝ)) :
    Continuous (fun p : I × Torus => shear wiggle p.1 p.2) := by
  change Continuous (fun p : I × Torus => (p.2.1,p.2.2-(((p.1:ℝ)*wiggle p.2.1:ℝ):Circle)))
  fun_prop

theorem shear_inverse_joint_continuous (wiggle : C(Circle,ℝ)) :
    Continuous (fun p : I × Torus => (shear wiggle p.1).symm p.2) := by
  change Continuous (fun p : I × Torus => (p.2.1,p.2.2+(((p.1:ℝ)*wiggle p.2.1:ℝ):Circle)))
  fun_prop

/-- A genuine ambient isotopy on the torus, not merely equality of homology
or linking numbers. -/
structure AmbientIsotopy (source target : C(Circle,Torus)) where
  map : I → Torus ≃ₜ Torus
  continuous : Continuous (fun p : I × Torus => map p.1 p.2)
  inverse_continuous : Continuous (fun p : I × Torus => (map p.1).symm p.2)
  starts : ∀ p, map 0 p=p
  finishes : ∀ θ, map 1 (source θ)=target θ

/-- Every graph section is isotopic to the canonical curve of its slope. -/
def straighten (slope : ℤ) (wiggle : C(Circle,ℝ)) :
    AmbientIsotopy (graph slope wiggle) (standard slope) where
  map := fun t => shear wiggle t
  continuous := shear_joint_continuous wiggle
  inverse_continuous := shear_inverse_joint_continuous wiggle
  starts := shear_zero wiggle
  finishes := shear_one_graph slope wiggle

/-- Abstract integer correction `turns = desired - initial`. Identifying the
runtime helix with this section still requires construction of its collar
coordinates and periodic residual. -/
def corrected (initial desired : ℤ) (wiggle localResidual : C(Circle,ℝ)) : C(Circle,Torus) :=
  graph (initial+(desired-initial)) (wiggle+(desired-initial) • localResidual)

theorem corrected_isotopy (initial desired : ℤ) (wiggle localResidual : C(Circle,ℝ)) :
    Nonempty (AmbientIsotopy (corrected initial desired wiggle localResidual) (standard desired)) := by
  have h : initial+(desired-initial)=desired := by omega
  unfold corrected
  rw [h]
  exact ⟨straighten desired _⟩

end
end JonesRec.SkeinUV.PeripheralTorus
#print axioms JonesRec.SkeinUV.PeripheralTorus.corrected_isotopy
