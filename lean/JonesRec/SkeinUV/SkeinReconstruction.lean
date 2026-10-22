import JonesRec.SkeinUV.SharedAttachment
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Reconstruction takes place before attachment. Attachment is a map of
skein presentations, preserving their pre-existing defining relations. Neither
presentation is defined by the rows produced by the U/V algorithm.

The native scalar evaluation and the assembly interpretation deliberately have
different names and codomains. Scalar equality is used only via an injective
observation map on the pre-attachment module.
-/
namespace JonesRec.SkeinUV.SkeinReconstruction
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- A skein presentation of a specified ambient manifold. The relation family
is its defining geometric skein/framing/isotopy family, chosen independently
of the evaluated source diagrams and computed polynomials. -/
structure Presentation (K : Type*) [Field K] where
  Diagram : Type
  relations : Set (Diagram →₀ K)

def Presentation.relationSpace (S : Presentation K) : Submodule K (S.Diagram →₀ K) :=
  Submodule.span K S.relations
abbrev Presentation.Module (S : Presentation K) :=
  (S.Diagram →₀ K) ⧸ S.relationSpace

def Presentation.classOf (S : Presentation K) (d : S.Diagram) : S.Module :=
  S.relationSpace.mkQ (Finsupp.single d 1)

/-- The inclusion acts on diagrams and preserves defining local relations.
This is a condition on the ambient inclusion, not on computed slide rows. -/
structure Inclusion (S T : Presentation K) where
  diagram : S.Diagram → T.Diagram
  preserves : ∀ r∈S.relations,
    Finsupp.lmapDomain K K diagram r ∈ T.relationSpace

def Inclusion.freeMap {S T : Presentation K} (i : Inclusion S T) :
    (S.Diagram →₀ K) →ₗ[K] (T.Diagram →₀ K) :=
  Finsupp.lmapDomain K K i.diagram

theorem Inclusion.respects {S T : Presentation K} (i : Inclusion S T) :
    S.relationSpace ≤ T.relationSpace.comap i.freeMap := by
  apply Submodule.span_le.mpr
  intro r hr
  exact i.preserves r hr

/-- The map i_* induced on the genuine ambient skein presentations. -/
def Inclusion.map {S T : Presentation K} (i : Inclusion S T) :
    S.Module →ₗ[K] T.Module :=
  S.relationSpace.mapQ T.relationSpace i.freeMap i.respects

@[simp] theorem Inclusion.map_class {S T : Presentation K} (i : Inclusion S T)
    (d : S.Diagram) : i.map (S.classOf d)=T.classOf (i.diagram d) := by
  simp [Inclusion.map,Presentation.classOf,Submodule.mapQ_apply,Inclusion.freeMap]

/-- Polynomial realization and scalar observation on the PRE-attachment
module. Injectivity belongs here; it is not demanded after attachment. -/
structure Reconstruction (S : Presentation K) (V : Type*) [AddCommGroup V] [Module K V] where
  realize : K[X] →ₗ[K] S.Module
  observe : S.Module →ₗ[K] V
  faithful : Function.Injective observe

def Reconstruction.scalar {S : Presentation K} {V : Type*}
    [AddCommGroup V] [Module K V] (r : Reconstruction S V) : K[X] →ₗ[K] V :=
  r.observe.comp r.realize

/-- Two independently established scalar evaluations identify a skein class
only because observation is faithful before attachment. -/
theorem Reconstruction.reconstruct {S : Presentation K} {V : Type*}
    [AddCommGroup V] [Module K V] (r : Reconstruction S V)
    (p : K[X]) (d : S.Diagram) (nativeValue : V)
    (polynomial_evaluation : r.scalar p=nativeValue)
    (diagram_evaluation : r.observe (S.classOf d)=nativeValue) :
    r.realize p=S.classOf d := by
  apply r.faithful
  exact polynomial_evaluation.trans diagram_evaluation.symm

/-- This, and not a list of scalar evaluations, is the assembly meaning map. -/
def Reconstruction.meaning {S T : Presentation K} {V : Type*}
    [AddCommGroup V] [Module K V] (r : Reconstruction S V)
    (i : Inclusion S T) : K[X] →ₗ[K] T.Module := i.map.comp r.realize

/-- Reconstruct first, then attach. No attachment relation is used to justify
reconstruction and no scalar observation is assumed faithful on the target. -/
theorem Reconstruction.meaning_class {S T : Presentation K} {V : Type*}
    [AddCommGroup V] [Module K V] (r : Reconstruction S V) (i : Inclusion S T)
    (p : K[X]) (d : S.Diagram) (nativeValue : V)
    (polynomial_evaluation : r.scalar p=nativeValue)
    (diagram_evaluation : r.observe (S.classOf d)=nativeValue) :
    r.meaning i p=T.classOf (i.diagram d) := by
  change i.map (r.realize p)=_
  rw [r.reconstruct p d nativeValue polynomial_evaluation diagram_evaluation,i.map_class]

/-- The three-step hslides implication for every index: faithful pre-attachment
reconstruction, the inclusion map, then the geometric equality in H. The
scalar values on the two sides are deliberately allowed to differ. -/
theorem Reconstruction.hslides {S T : Presentation K} {V J : Type*}
    [AddCommGroup V] [Module K V] (r : Reconstruction S V) (i : Inclusion S T)
    (left right : J → K[X]) (leftDiagram rightDiagram : J → S.Diagram)
    (leftValue rightValue : J → V)
    (left_polynomial : ∀ j, r.scalar (left j)=leftValue j)
    (right_polynomial : ∀ j, r.scalar (right j)=rightValue j)
    (left_diagram : ∀ j, r.observe (S.classOf (leftDiagram j))=leftValue j)
    (right_diagram : ∀ j, r.observe (S.classOf (rightDiagram j))=rightValue j)
    (geometric_slide : ∀ j, T.classOf (i.diagram (rightDiagram j))=
      T.classOf (i.diagram (leftDiagram j))) :
    ∀ j, r.meaning i (right j)=r.meaning i (left j) := by
  intro j
  rw [r.meaning_class i _ _ _ (right_polynomial j) (right_diagram j),
    r.meaning_class i _ _ _ (left_polynomial j) (left_diagram j)]
  exact geometric_slide j

end
end JonesRec.SkeinUV.SkeinReconstruction
#print axioms JonesRec.SkeinUV.SkeinReconstruction.Inclusion.map_class
#print axioms JonesRec.SkeinUV.SkeinReconstruction.Reconstruction.reconstruct
#print axioms JonesRec.SkeinUV.SkeinReconstruction.Reconstruction.hslides
