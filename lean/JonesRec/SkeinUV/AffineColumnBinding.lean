import JonesRec.SkeinUV.AffineNativeUV

/-! Per-column source binding for the public affine U/V producer.
The target is its native TL/6j diagram calculation in the proved chamber,
not an arbitrary interpretation of an external quotient. All four families
retain their exact original source jobs and all in-range rows are present. -/
namespace JonesRec.SkeinUV.Producer.Affine
open RationalReplay RationalReplay.Wire
noncomputable section

inductive SourceSide where
  | left | right | u | v
  deriving DecidableEq

def Result.sourceJob {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) : SourceSide → Certificate.Job Label
  | .left => R.request.left
  | .right => R.request.right
  | .u => R.request.u
  | .v => R.request.v

def Result.sourceRows {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) : SourceSide → List (List ProductionPolynomial.Term)
  | .left => R.result.source.left.rows
  | .right => R.result.source.right.rows
  | .u => R.result.source.u.rows
  | .v => R.result.source.v.rows

theorem nativeMeaning_length (J : Certificate.Job Label) (a b : ℤ) :
    (nativeMeaning J a b).length=J.diagram.count := by
  simp [nativeMeaning,columns]

/-- One common chamber works for every source family, not four independently
chosen parameter specializations. -/
theorem Result.sources_native {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) :
    ∃ B : ℤ, ∀ b≥B, ∃ low : ℤ, ∀ a≥low, ∀ side : SourceSide,
      specializedRows (R.sourceRows side) a b=nativeMeaning (R.sourceJob side) a b := by
  obtain ⟨B,hB⟩ := R.native
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨low,hLow⟩ := hB b hb
  refine ⟨low,fun a ha side => ?_⟩
  rcases hLow a ha with ⟨hl,hr,hu,hv⟩
  cases side
  · exact hl
  · exact hr
  · exact hu
  · exact hv

theorem Result.sourceRows_length {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) (side : SourceSide) :
    (R.sourceRows side).length=(R.sourceJob side).diagram.count := by
  obtain ⟨B,hB⟩ := R.sources_native
  obtain ⟨low,hLow⟩ := hB B le_rfl
  have h := congrArg List.length (hLow low le_rfl side)
  simpa only [specializedRows,List.length_map,nativeMeaning_length] using h

/-- Every valid source index has an actual row whose evaluation equals the
native diagram's column. No zero default or truncated output can satisfy it. -/
theorem Result.source_entries {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) :
    ∃ B : ℤ, ∀ b≥B, ∃ low : ℤ, ∀ a≥low, ∀ side : SourceSide,
      ∀ j : Fin (R.sourceJob side).diagram.count,
      ∃ row : List ProductionPolynomial.Term,
        (R.sourceRows side)[j.val]?=some row ∧
        (rowExpression row).eval
          (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b))=
          (nativeMeaning (R.sourceJob side) a b).getD j.val 0 := by
  obtain ⟨B,hB⟩ := R.sources_native
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨low,hLow⟩ := hB b hb
  refine ⟨low,fun a ha side j => ?_⟩
  have hj : j.val<(R.sourceRows side).length := by
    rw [R.sourceRows_length]
    exact j.isLt
  refine ⟨(R.sourceRows side)[j.val],List.getElem?_eq_getElem hj,?_⟩
  have h := congrArg (fun xs : List FormalField => xs.getD j.val 0) (hLow a ha side)
  have hn : j.val<(specializedRows (R.sourceRows side) a b).length := by
    simpa [specializedRows] using hj
  rw [List.getD_eq_getElem _ _ hn] at h
  simpa only [specializedRows,List.getElem_map] using h

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.sources_native
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.sourceRows_length
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.source_entries
