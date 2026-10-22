import JonesRec.SkeinUV.NativeUVAssembly
import JonesRec.SkeinUV.LiteratureInputs

/-! Apply the adopted Lê theorem to the retained production source.

The classical framed-slide theorem is an imported attachment context, not a
fresh goal and not a hypothesis that the produced slide rows vanish. The
remaining bindings identify these particular source diagrams with the two
closures in that context. All framing and exterior gluing are composed here. -/
namespace JonesRec.SkeinUV.Producer.Affine
open Polynomial RationalReplay RationalReplay.Wire ProductionAssembly LiteratureInputs
noncomputable section
variable {M N : Type*} [AddCommGroup M] [Module FormalField M]
  [AddCommGroup N] [Module FormalField N]

/-- Apply the single accepted local framed-slide theorem under every
independent exterior gluing. No production `hslides` premise is supplied. -/
theorem Result.hslides_from_Le {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) (attachment : FramedAttachment N)
    (meaning : FormalField[X] →ₗ[FormalField] M)
    (close : Fin (2*R.result.checked.slides.rank-2) → N →ₗ[FormalField] M)
    (leftSource : ∀ j, meaning (R.result.checked.slides.left j)=close j attachment.left)
    (rightSource : ∀ j, meaning (R.result.checked.slides.right j)=close j attachment.right) :
    ∀ j, meaning (R.result.checked.slides.right j)=meaning (R.result.checked.slides.left j) := by
  intro j
  rw [leftSource,rightSource,attachment.exterior_slide close j]

/-- Public native TL/6j and U/V theorem using the adopted Lê result.
Only the concrete source-to-attachment identifications remain as bindings;
the standard local theorem and its all-exterior consequence are supplied. -/
theorem Result.native_UV_from_Le {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) (attachment : FramedAttachment N)
    (meaning : FormalField[X] →ₗ[FormalField] M)
    (close : Fin (2*R.result.checked.slides.rank-2) → N →ₗ[FormalField] M)
    (leftSource : ∀ j, meaning (R.result.checked.slides.left j)=close j attachment.left)
    (rightSource : ∀ j, meaning (R.result.checked.slides.right j)=close j attachment.right) :
    (∃ B : ℤ, ∀ b≥B, ∃ low : ℤ, ∀ a≥low, ∀ side : SourceSide,
      specializedRows (R.sourceRows side) a b=nativeMeaning (R.sourceJob side) a b) ∧
    (∀ v : Fin R.request.rank → FormalField,
      (∑ i, (Matrix.mulVec (Certificate.outputMatrix R.output.1 R.request.rank) v) i •
        meaning (X^i.val))=
        (R.result.source.input.u.columns Formal.A Formal.x R.request.rank).sourceAction
          Formal.A ι .U meaning v ∧
      (∑ i, (Matrix.mulVec (Certificate.outputMatrix R.output.2 R.request.rank) v) i •
        meaning (X^i.val))=
        (R.result.source.input.v.columns Formal.A Formal.x R.request.rank).sourceAction
          Formal.A ι .V meaning v) :=
  R.native_UV meaning (R.hslides_from_Le attachment meaning close leftSource rightSource)

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.hslides_from_Le
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.native_UV_from_Le
