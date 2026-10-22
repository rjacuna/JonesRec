import JonesRec.SkeinUV.NativeUVAssembly
import JonesRec.SkeinUV.SkeinInterpretationLiterature

/-! Final composition of reconstruction, attachment, slide reduction and U/V
assembly. The source-observation equalities are the upstream bindings from
the diagram interpreter. No equality of output matrices, reconstructed skein
classes, or production slide rows is an input.

The diagram families below are the prepared source diagrams (including the
recorded coefficient reflection). The producer already accounts for diagram
framing. Only the final surface/slope correction is applied by `diagramAction`.
The target is the actual attachment presentation supplied by the adopted
literature, not a quotient defined from the computed rows.
-/
namespace JonesRec.SkeinUV.AttachedUV
open Polynomial ProductionAssembly SkeinReconstruction LiteratureInputs
noncomputable section
variable {K : Type*} [Field K]

/-- Geometric peripheral action, defined from the source diagrams before
reduction and independently of the output matrices. -/
def diagramAction {S T : Presentation K} (i : Inclusion S T) {n : ℕ}
    (diagrams : Fin n → S.Diagram) (correction : K) : (Fin n → K) →ₗ[K] T.Module where
  toFun v := ∑ j, v j • (correction • T.classOf (i.diagram (diagrams j)))
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp [smul_smul,Finset.smul_sum,mul_assoc]

/-- Coordinates in the independently given attachment interpretation. -/
def basisMap {S T : Presentation K} {A : Kˣ} {x : K}
    {tl : S.Diagram → RatFunc K} (B : FramedBracket S A x tl)
    (i : Inclusion S T) (n : ℕ) : (Fin n → K) →ₗ[K] T.Module where
  toFun v := ∑ j, v j • B.meaning i (X^j.val)
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp [smul_smul,Finset.smul_sum]

/-- Reconstruct all columns and extend their geometric meanings linearly.
This is before any slide reduction or final matrix is consulted. -/
theorem reconstructed_action {S T : Presentation K} {A : Kˣ} {x : K}
    {tl : S.Diagram → RatFunc K} (B : FramedBracket S A x tl)
    (i : Inclusion S T) (H : TwoHandle B T i) {n : ℕ}
    (D : Columns K n) (ι : K ≃+* K) (side : Side)
    (diagrams : Fin n → S.Diagram)
    (source : ∀ j, CharacterReconstruction.observe A (D.prepared A ι j)=tl (diagrams j)) :
    D.sourceAction A ι side (B.meaning i) =
      diagramAction i diagrams (Framing.factor A (-D.surfaceWrithe-D.slopeValue side)) := by
  apply LinearMap.ext
  intro v
  change (∑ j, v j • (Framing.factor A (-D.surfaceWrithe-D.slopeValue side) •
      B.meaning i (D.prepared A ι j))) = _
  simp_rw [B.reconstruct i H _ _ (source _)]
  rfl

end
end JonesRec.SkeinUV.AttachedUV

namespace JonesRec.SkeinUV.Producer.Certificate
open Polynomial ProductionAssembly SkeinReconstruction LiteratureInputs AttachedUV
noncomputable section
variable {C K : Type*} [DecidableEq C] [Field K]
variable {A x : Kˣ} {ι : K ≃+* K}

/-- Final accepted-result theorem. It consumes only the upstream scalar
observations and the adopted geometric slide. Reconstruction discharges the
source-class identities; slide reduction and serialization supply both output
actions, for every vector. No basis equivalence or degree bound is supplied.
-/
theorem Result.attached_UV {R : Request C} (Z : Result R A x ι)
    {S T : Presentation K} {tl : S.Diagram → RatFunc K}
    (B : FramedBracket S A (x:K) tl) (i : Inclusion S T) (H : TwoHandle B T i)
    (left right : Fin (2*Z.checked.slides.rank-2) → S.Diagram)
    (leftObservation : ∀ j,
      CharacterReconstruction.observe A (Z.checked.slides.left j)=tl (left j))
    (rightObservation : ∀ j,
      CharacterReconstruction.observe A (Z.checked.slides.right j)=tl (right j))
    (slide : ∀ j, FramedHandleSlide.Literature
      (T.classOf (i.diagram (left j))) (T.classOf (i.diagram (right j))))
    (uDiagram vDiagram : Fin R.rank → S.Diagram)
    (uObservation : ∀ j, CharacterReconstruction.observe A
      ((Z.source.input.u.columns A x R.rank).prepared A ι j)=tl (uDiagram j))
    (vObservation : ∀ j, CharacterReconstruction.observe A
      ((Z.source.input.v.columns A x R.rank).prepared A ι j)=tl (vDiagram j)) :
    (Z.output.1.length=R.rank ∧ Z.output.2.length=R.rank ∧
      (∀ row∈Z.output.1, row.length=R.rank) ∧
      (∀ row∈Z.output.2, row.length=R.rank)) ∧
    (∀ v : Fin R.rank → K,
      basisMap B i R.rank (Matrix.mulVec (outputMatrix Z.output.1 R.rank) v)=
        diagramAction i uDiagram
          (Framing.factor A (-R.uOptions.surfaceWrithe-R.uOptions.slope.getD Side.U.defaultSlope)) v ∧
      basisMap B i R.rank (Matrix.mulVec (outputMatrix Z.output.2 R.rank) v)=
        diagramAction i vDiagram
          (Framing.factor A (-R.vOptions.surfaceWrithe-R.vOptions.slope.getD Side.V.defaultSlope)) v) := by
  have hs := B.slides i H left right Z.checked.slides.left Z.checked.slides.right
    leftObservation rightObservation slide
  have hu := reconstructed_action B i H (Z.source.input.u.columns A x R.rank) ι .U uDiagram uObservation
  have hv := reconstructed_action B i H (Z.source.input.v.columns A x R.rank) ι .V vDiagram vObservation
  refine ⟨Z.output_shape,fun v => ?_⟩
  have hout := Z.output_actions (B.meaning i) hs v
  rw [hu,hv] at hout
  exact hout

end
end JonesRec.SkeinUV.Producer.Certificate

#print axioms JonesRec.SkeinUV.AttachedUV.reconstructed_action
#print axioms JonesRec.SkeinUV.Producer.Certificate.Result.attached_UV

namespace JonesRec.SkeinUV.Producer.Affine
open Polynomial ProductionAssembly SkeinReconstruction LiteratureInputs AttachedUV
open RationalReplay RationalReplay.Wire
noncomputable section

/-- One public affine endpoint: all four source families have the native
TL/6j values in a common chamber, the published arrays are square, and both
matrices act as the framed attached peripheral diagrams on every vector.
The remaining source-observation inputs are exactly items 1--2 upstream;
the final assembly and reconstruction require no additional conclusions.
-/
theorem Result.attached_UV {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) {S T : Presentation FormalField}
    {tl : S.Diagram → RatFunc FormalField}
    (B : FramedBracket S Formal.A (Formal.x:FormalField) tl)
    (i : Inclusion S T) (H : TwoHandle B T i)
    (left right : Fin (2*R.result.checked.slides.rank-2) → S.Diagram)
    (leftObservation : ∀ j,
      CharacterReconstruction.observe Formal.A (R.result.checked.slides.left j)=tl (left j))
    (rightObservation : ∀ j,
      CharacterReconstruction.observe Formal.A (R.result.checked.slides.right j)=tl (right j))
    (slide : ∀ j, FramedHandleSlide.Literature
      (T.classOf (i.diagram (left j))) (T.classOf (i.diagram (right j))))
    (uDiagram vDiagram : Fin R.request.rank → S.Diagram)
    (uObservation : ∀ j, CharacterReconstruction.observe Formal.A
      ((R.result.source.input.u.columns Formal.A Formal.x R.request.rank).prepared Formal.A ι j)=tl (uDiagram j))
    (vObservation : ∀ j, CharacterReconstruction.observe Formal.A
      ((R.result.source.input.v.columns Formal.A Formal.x R.request.rank).prepared Formal.A ι j)=tl (vDiagram j)) :
    (∃ bound : ℤ, ∀ b≥bound, ∃ low : ℤ, ∀ a≥low, ∀ side : SourceSide,
      specializedRows (R.sourceRows side) a b=nativeMeaning (R.sourceJob side) a b) ∧
    (R.output.1.length=R.request.rank ∧ R.output.2.length=R.request.rank ∧
      (∀ row∈R.output.1, row.length=R.request.rank) ∧
      (∀ row∈R.output.2, row.length=R.request.rank)) ∧
    (∀ v : Fin R.request.rank → FormalField,
      basisMap B i R.request.rank (Matrix.mulVec (Certificate.outputMatrix R.output.1 R.request.rank) v)=
        diagramAction i uDiagram (Framing.factor Formal.A
          (-R.request.uOptions.surfaceWrithe-R.request.uOptions.slope.getD Side.U.defaultSlope)) v ∧
      basisMap B i R.request.rank (Matrix.mulVec (Certificate.outputMatrix R.output.2 R.request.rank) v)=
        diagramAction i vDiagram (Framing.factor Formal.A
          (-R.request.vOptions.surfaceWrithe-R.request.vOptions.slope.getD Side.V.defaultSlope)) v) := by
  exact ⟨R.sources_native, R.result.attached_UV B i H left right leftObservation rightObservation
    slide uDiagram vDiagram uObservation vObservation⟩

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.attached_UV
