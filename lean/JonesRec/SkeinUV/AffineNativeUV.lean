import JonesRec.SkeinUV.AffineNativeColumns

namespace JonesRec.SkeinUV.Producer.Affine
open RationalReplay RationalReplay.Wire
noncomputable section

private theorem input_compile_components (I : Input) (request : Certificate.Request Label)
    (accepted : I.compile=some request) :
    I.left.compile=some request.left ∧ I.right.compile=some request.right ∧
      I.u.compile=some request.u ∧ I.v.compile=some request.v := by
  cases hl : I.left.compile with
  | none => simp [Input.compile,hl] at accepted
  | some left =>
    cases hr : I.right.compile with
    | none => simp [Input.compile,hl,hr] at accepted
    | some right =>
      cases hu : I.u.compile with
      | none => simp [Input.compile,hl,hr,hu] at accepted
      | some u =>
        cases hv : I.v.compile with
        | none => simp [Input.compile,hl,hr,hu,hv] at accepted
        | some v =>
          simp [Input.compile,hl,hr,hu,hv] at accepted
          subst request
          exact ⟨rfl,rfl,rfl,rfl⟩

/-- For every accepted public U/V production result, all four complete
serialized column families specialize to the native diagram producer.
Acceptance supplies the original diagrams, full scalar certificates, finite
channel completeness, support preservation, and all tuple updates. No Trace,
intermediate frontier, scalar agreement, or example computation is assumed. -/
theorem Result.native {I : Input} {ι : FormalField ≃+* FormalField} (R : Result I ι) :
    ∃ B : ℤ, ∀ b≥B, ∃ low : ℤ, ∀ a≥low,
      specializedRows R.result.source.left.rows a b=nativeMeaning R.request.left a b ∧
      specializedRows R.result.source.right.rows a b=nativeMeaning R.request.right a b ∧
      specializedRows R.result.source.u.rows a b=nativeMeaning R.request.u a b ∧
      specializedRows R.result.source.v.rows a b=nativeMeaning R.request.v a b := by
  obtain ⟨hl,hr,hu,hv⟩ := input_compile_components I R.request R.compiled
  exact chamber_and _ _ (compiled_produced_native I.left R.request.left hl R.result.source.left)
    (chamber_and _ _ (compiled_produced_native I.right R.request.right hr R.result.source.right)
      (chamber_and _ _ (compiled_produced_native I.u R.request.u hu R.result.source.u)
        (compiled_produced_native I.v R.request.v hv R.result.source.v)))

/-- The actual published matrices retain the checked assembly binding while
all their source columns have the native diagram meaning above. -/
theorem Result.native_output {I : Input} {ι : FormalField ≃+* FormalField} (R : Result I ι) :
    R.output=(ProductionAssembly.rowMajor R.result.checked.matrices.1,
      ProductionAssembly.rowMajor R.result.checked.matrices.2) ∧
    ∃ B : ℤ, ∀ b≥B, ∃ low : ℤ, ∀ a≥low,
      specializedRows R.result.source.left.rows a b=nativeMeaning R.request.left a b ∧
      specializedRows R.result.source.right.rows a b=nativeMeaning R.request.right a b ∧
      specializedRows R.result.source.u.rows a b=nativeMeaning R.request.u a b ∧
      specializedRows R.result.source.v.rows a b=nativeMeaning R.request.v a b :=
  ⟨rfl,R.native⟩

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.native
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.native_output
