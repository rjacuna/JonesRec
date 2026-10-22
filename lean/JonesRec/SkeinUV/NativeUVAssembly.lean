import JonesRec.SkeinUV.AffineColumnBinding
import JonesRec.SkeinUV.ProductionSourceAction

/-! Public U/V assembly in the existing native TL/6j target.

The source correspondence and actual serialized matrix action are combined
for one successful public result. Native evaluation includes the diagram
framing; sourceAction applies the recorded reflection and surface/slope
correction exactly once. The unconditional certificate expresses the output
residual as a combination of the actual source slide rows. An upstream
geometric slide relation additionally gives equality in the attached target. -/
namespace JonesRec.SkeinUV.Producer.Affine
open Polynomial RationalReplay RationalReplay.Wire ProductionAssembly
noncomputable section
variable {M : Type*} [AddCommGroup M] [Module FormalField M]

/-- Every public result has both the complete native source correspondence
and the exact U/V actions on arbitrary vectors. There are no supplied
operator, basis-equivalence, degree, or coefficient-transport identities.
The relation premise is supplied by the adopted Lê theorem in
`NativeUVLiterature`, after identifying the particular source closures. -/
theorem Result.native_UV {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) (meaning : FormalField[X] →ₗ[FormalField] M)
    (hslides : ∀ j, meaning (R.result.checked.slides.right j)=
      meaning (R.result.checked.slides.left j)) :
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
          Formal.A ι .V meaning v) := by
  exact ⟨R.sources_native,fun v => R.result.output_actions meaning hslides v⟩

/-- Unfolded final action on the original serialized peripheral columns.
The source producer already applied diagram framing, so only the recorded
mirror and the final surface/slope factors appear here. -/
theorem Result.output_source_columns {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) (meaning : FormalField[X] →ₗ[FormalField] M)
    (hslides : ∀ j, meaning (R.result.checked.slides.right j)=
      meaning (R.result.checked.slides.left j)) (v : Fin R.request.rank → FormalField) :
    (∑ i, (Matrix.mulVec (Certificate.outputMatrix R.output.1 R.request.rank) v) i •
      meaning (X^i.val))=
      ∑ j, v j • (Framing.factor Formal.A
        (-R.request.uOptions.surfaceWrithe-R.request.uOptions.slope.getD Side.U.defaultSlope) •
        meaning (ProductionConvention.reflected ι R.request.uOptions.mirror
          (ProductionPolynomial.realize Formal.A Formal.x
            (R.result.source.u.rows.getD j.val [])))) ∧
    (∑ i, (Matrix.mulVec (Certificate.outputMatrix R.output.2 R.request.rank) v) i •
      meaning (X^i.val))=
      ∑ j, v j • (Framing.factor Formal.A
        (-R.request.vOptions.surfaceWrithe-R.request.vOptions.slope.getD Side.V.defaultSlope) •
        meaning (ProductionConvention.reflected ι R.request.vOptions.mirror
          (ProductionPolynomial.realize Formal.A Formal.x
            (R.result.source.v.rows.getD j.val [])))) := by
  have h := R.result.output_actions meaning hslides v
  change _ = ((R.request.uOptions.dataset R.result.source.u.rows).columns
    Formal.A Formal.x R.request.rank).sourceAction Formal.A ι .U meaning v ∧
    _ = ((R.request.vOptions.dataset R.result.source.v.rows).columns
    Formal.A Formal.x R.request.rank).sourceAction Formal.A ι .V meaning v at h
  simpa only [Certificate.Options.sourceAction,Result.output] using h

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.native_UV
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.output_source_columns

namespace JonesRec.SkeinUV.Producer.Affine
open Polynomial RationalReplay RationalReplay.Wire ProductionAssembly
noncomputable section

/-- Unconditional public endpoint in the TL/6j algebra. Every accepted result
has native source values in one chamber, and both published matrix actions
agree with the unreduced source insertions modulo finite combinations of
its own slide rows. The combinations are concluded, never supplied. -/
theorem Result.native_UV_certificate {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) :
    (∃ B : ℤ, ∀ b≥B, ∃ low : ℤ, ∀ a≥low, ∀ side : SourceSide,
      specializedRows (R.sourceRows side) a b=nativeMeaning (R.sourceJob side) a b) ∧
    (∀ v : Fin R.request.rank → FormalField,
      ∃ cu cv : Fin (2*R.request.rank-2) → FormalField,
      (R.result.source.input.u.columns Formal.A Formal.x R.request.rank).sourceAction
          Formal.A ι .U (LinearMap.id : FormalField[X] →ₗ[FormalField] FormalField[X]) v -
        (∑ i, (Matrix.mulVec (Certificate.outputMatrix R.output.1 R.request.rank) v) i • X^i.val)=
        ∑ j, cu j •
          (((R.result.source.input.right.columns Formal.A Formal.x (2*R.request.rank-2)).prepared Formal.A ι j)-
           ((R.result.source.input.left.columns Formal.A Formal.x (2*R.request.rank-2)).prepared Formal.A ι j)) ∧
      (R.result.source.input.v.columns Formal.A Formal.x R.request.rank).sourceAction
          Formal.A ι .V (LinearMap.id : FormalField[X] →ₗ[FormalField] FormalField[X]) v -
        (∑ i, (Matrix.mulVec (Certificate.outputMatrix R.output.2 R.request.rank) v) i • X^i.val)=
        ∑ j, cv j •
          (((R.result.source.input.right.columns Formal.A Formal.x (2*R.request.rank-2)).prepared Formal.A ι j)-
           ((R.result.source.input.left.columns Formal.A Formal.x (2*R.request.rank-2)).prepared Formal.A ι j))) := by
  exact ⟨R.sources_native,fun v => R.result.output_slide_combinations v⟩

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.native_UV_certificate
