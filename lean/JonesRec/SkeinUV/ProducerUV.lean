import JonesRec.SkeinUV.ProducerSpecializedColumns

/-! Public source-to-U/V entry point. The only inputs are original diagrams,
scalar export certificates, checked arithmetic normalizations and the finite
slide-reduction metadata. Accepted results contain all source bindings. -/
namespace JonesRec.SkeinUV.Producer.Affine
open RationalReplay RationalReplay.Wire
noncomputable section

def colour : Label := ⟨1,0,0⟩
def root : Label := ⟨0,2,0⟩

structure Source where
  diagram : RawDiagram
  bounds : BoundsTable
  scalars : Syntax.Query Label → Option Wire.Certificate
  arithmetic : Syntax.Expr Label → Option Wire.Fraction

def Source.compile (S : Source) : Option (Certificate.Job Label) :=
  S.diagram.compile colour root S.bounds S.scalars S.arithmetic

structure Input where
  rank : ℕ
  leading : List ProductionSlides.LeadingUnit
  left : Source
  right : Source
  u : Source
  v : Source
  leftOptions : Certificate.Options := {}
  rightOptions : Certificate.Options := {}
  uOptions : Certificate.Options := {}
  vOptions : Certificate.Options := {}

def Input.compile (I : Input) : Option (Certificate.Request Label) := do
  return {
    rank := I.rank
    leading := I.leading
    left := ← I.left.compile
    right := ← I.right.compile
    u := ← I.u.compile
    v := ← I.v.compile
    leftOptions := I.leftOptions
    rightOptions := I.rightOptions
    uOptions := I.uOptions
    vOptions := I.vOptions }

structure Result (I : Input) (ι : FormalField ≃+* FormalField) where
  request : Certificate.Request Label
  compiled : I.compile=some request
  result : Certificate.Result request Formal.A Formal.x ι

/-- A failure in any diagram, scalar, intermediate normalization, descent,
column bound, slide degree or assembly check rejects the complete result. -/
def produce (I : Input) (ι : FormalField ≃+* FormalField) : Option (Result I ι) :=
  match h : I.compile with
  | none => none
  | some request =>
    match Certificate.assemble request Formal.A Formal.x ι with
    | none => none
    | some result => some ⟨request,h,result⟩

/-- The entry point publishes exactly the two assembled row-major matrices. -/
def Result.output {I : Input} {ι : FormalField ≃+* FormalField} (R : Result I ι) := R.result.output

def meaning (J : Certificate.Job Label) : List FormalField :=
  J.diagram.run J.geometry (Syntax.evalScalars (formalMap.comp (algebraMap ℚ Poly))
    (fun q => (J.spec q).eval formalMap) (Syntax.scalars Label))

def evaluateRows (rows : List (List ProductionPolynomial.Term)) : List FormalField :=
  rows.map (fun row => (ProductionPolynomial.realize Formal.A Formal.x row).eval
    (-(((Formal.A^(2:ℤ)*Formal.v^(4:ℤ):FormalFieldˣ):FormalField)+
      (((Formal.A^(2:ℤ)*Formal.v^(4:ℤ))⁻¹:FormalFieldˣ):FormalField))))

/-- Universal checked-model theorem. There are no assumptions equating a
reported scalar, intermediate dictionary, descended column or final matrix
to its intended value. All four source jobs have passed the same pipeline. -/
theorem Result.correct {I : Input} {ι : FormalField ≃+* FormalField} (R : Result I ι) :
    evaluateRows R.result.source.left.rows=meaning R.request.left ∧
    evaluateRows R.result.source.right.rows=meaning R.request.right ∧
    evaluateRows R.result.source.u.rows=meaning R.request.u ∧
    evaluateRows R.result.source.v.rows=meaning R.request.v ∧
    R.output=(ProductionAssembly.rowMajor R.result.checked.matrices.1,
      ProductionAssembly.rowMajor R.result.checked.matrices.2) := by
  exact ⟨R.result.source.left.formal,R.result.source.right.formal,
    R.result.source.u.formal,R.result.source.v.formal,rfl⟩

/-- The serialized rows after substituting u=A^a and v=A^b. Their character
powers are interpreted by the same rational expressions as the formal rows. -/
def specializedRows (rows : List (List ProductionPolynomial.Term)) (a b : ℤ) : List FormalField :=
  rows.map (fun row => (rowExpression row).eval
    (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b)))

def specializedMeaning (J : Certificate.Job Label) (a b : ℤ) : List FormalField :=
  J.diagram.run J.geometry
    (Syntax.evalScalars ((evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b)).comp
      (algebraMap ℚ Poly)) (fun q => (J.spec q).eval
        (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b))) (Syntax.scalars Label))

/-- Every successful public result supplies all four specialized column
identities in one common chamber. The source-to-native support transport is
separate: `specializedMeaning` still follows the affine control flow. -/
theorem Result.specialized {I : Input} {ι : FormalField ≃+* FormalField} (R : Result I ι) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ low : ℤ, ∀ a ≥ low,
      specializedRows R.result.source.left.rows a b=specializedMeaning R.request.left a b ∧
      specializedRows R.result.source.right.rows a b=specializedMeaning R.request.right a b ∧
      specializedRows R.result.source.u.rows a b=specializedMeaning R.request.u a b ∧
      specializedRows R.result.source.v.rows a b=specializedMeaning R.request.v a b := by
  exact chamber_and _ _ (produced_columns_specialize R.result.source.left)
    (chamber_and _ _ (produced_columns_specialize R.result.source.right)
      (chamber_and _ _ (produced_columns_specialize R.result.source.u)
        (produced_columns_specialize R.result.source.v)))

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.correct

#print axioms JonesRec.SkeinUV.Producer.Affine.Result.specialized
