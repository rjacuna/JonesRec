import JonesRec.SkeinUV.SkeinReconstruction

/-! The assembly meaning map is i_* ∘ realize. Reconstruction is discharged
before applying the geometric slide in the attached manifold. The hypotheses
below are scalar evaluator correctness and geometric inputs, not assumed
skein equality of produced polynomials or an assumed production hslides.
-/
namespace JonesRec.SkeinUV.Producer.Certificate
open Polynomial ProductionAssembly SkeinReconstruction
noncomputable section
variable {C K V : Type*} [DecidableEq C] [Field K]
  [AddCommGroup V] [Module K V]
variable {A x : Kˣ} {ι : K ≃+* K}

/-- Reconstruction followed by attachment supplies the exact hslides premise
required by the existing matrix assembly. The two native scalar families
may differ; only their attached diagram classes are identified. -/
theorem Result.reconstructed_hslides {R : Request C} (Z : Result R A x ι)
    {H₀ H : Presentation K} (reconstruction : Reconstruction H₀ V)
    (attachment : Inclusion H₀ H)
    (leftDiagram rightDiagram : Fin (2*Z.checked.slides.rank-2) → H₀.Diagram)
    (leftNative rightNative : Fin (2*Z.checked.slides.rank-2) → V)
    (left_evaluation : ∀ j,
      reconstruction.scalar (Z.checked.slides.left j)=leftNative j)
    (right_evaluation : ∀ j,
      reconstruction.scalar (Z.checked.slides.right j)=rightNative j)
    (left_geometry : ∀ j,
      reconstruction.observe (H₀.classOf (leftDiagram j))=leftNative j)
    (right_geometry : ∀ j,
      reconstruction.observe (H₀.classOf (rightDiagram j))=rightNative j)
    (slide : ∀ j, H.classOf (attachment.diagram (rightDiagram j))=
      H.classOf (attachment.diagram (leftDiagram j))) :
    ∀ j, reconstruction.meaning attachment (Z.checked.slides.right j)=
      reconstruction.meaning attachment (Z.checked.slides.left j) :=
  reconstruction.hslides attachment Z.checked.slides.left Z.checked.slides.right
    leftDiagram rightDiagram leftNative rightNative
    left_evaluation right_evaluation left_geometry right_geometry slide

/-- Public matrix-action consequence of the pre-attachment reconstruction
and the geometric slide after attachment. No quotient by output rows is used
and no faithfulness assumption is made about the attachment map. -/
theorem Result.actions_after_attachment {R : Request C} (Z : Result R A x ι)
    {H₀ H : Presentation K} (reconstruction : Reconstruction H₀ V)
    (attachment : Inclusion H₀ H)
    (leftDiagram rightDiagram : Fin (2*Z.checked.slides.rank-2) → H₀.Diagram)
    (leftNative rightNative : Fin (2*Z.checked.slides.rank-2) → V)
    (left_evaluation : ∀ j,
      reconstruction.scalar (Z.checked.slides.left j)=leftNative j)
    (right_evaluation : ∀ j,
      reconstruction.scalar (Z.checked.slides.right j)=rightNative j)
    (left_geometry : ∀ j,
      reconstruction.observe (H₀.classOf (leftDiagram j))=leftNative j)
    (right_geometry : ∀ j,
      reconstruction.observe (H₀.classOf (rightDiagram j))=rightNative j)
    (slide : ∀ j, H.classOf (attachment.diagram (rightDiagram j))=
      H.classOf (attachment.diagram (leftDiagram j)))
    (v : Fin R.rank → K) :
    (∑ i, (Matrix.mulVec (outputMatrix Z.output.1 R.rank) v) i •
        reconstruction.meaning attachment (X^i.val))=
      (Z.source.input.u.columns A x R.rank).sourceAction
        A ι .U (reconstruction.meaning attachment) v ∧
    (∑ i, (Matrix.mulVec (outputMatrix Z.output.2 R.rank) v) i •
        reconstruction.meaning attachment (X^i.val))=
      (Z.source.input.v.columns A x R.rank).sourceAction
        A ι .V (reconstruction.meaning attachment) v :=
  Z.output_actions (reconstruction.meaning attachment)
    (Z.reconstructed_hslides reconstruction attachment leftDiagram rightDiagram
      leftNative rightNative left_evaluation right_evaluation left_geometry right_geometry slide) v

end
end JonesRec.SkeinUV.Producer.Certificate
#print axioms JonesRec.SkeinUV.Producer.Certificate.Result.reconstructed_hslides
#print axioms JonesRec.SkeinUV.Producer.Certificate.Result.actions_after_attachment
