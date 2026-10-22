import JonesRec.SkeinUV.ProducerFormal
import JonesRec.SkeinUV.ProducerDictionary
import JonesRec.SkeinUV.ProductionUV

/-! A single checked route from all four source diagrams through scalar
certificates, full contraction/fusion, descent, serialization and final U/V
assembly. Successful construction retains the input bindings as proofs. -/
namespace JonesRec.SkeinUV.Producer.Certificate
open RationalReplay RationalReplay.Wire ProductionAssembly
noncomputable section

structure Job (C : Type*) where
  diagram : Diagram C
  geometry : Geometry C
  spec : Syntax.Query C → RationalReplay.Expr
  table : Syntax.Query C → Option Wire.Certificate
  arithmetic : Syntax.Expr C → Option Wire.Fraction

variable {C K : Type*} [DecidableEq C] [Field K]

def Job.output (J : Job C) : Option (List (List ProductionPolynomial.Term)) :=
  Replay.produce J.spec J.table J.arithmetic J.diagram J.geometry

structure Job.Produced (J : Job C) where
  rows : List (List ProductionPolynomial.Term)
  binding : J.output=some rows

def Job.run (J : Job C) : Option J.Produced :=
  match h : J.output with
  | none => none
  | some rows => some ⟨rows,h⟩

theorem Job.Produced.correct {J : Job C} (P : J.Produced)
    (f : ℚ →+* K) (A u v x : Kˣ)
    (hf : Function.Injective (evalPoly f A u v))
    (hx : (x:K) = -(((A^(2:ℤ)*u^(2:ℤ):Kˣ):K)+(((A^(2:ℤ)*u^(2:ℤ))⁻¹:Kˣ):K))) :
    P.rows.map (fun row => (ProductionPolynomial.realize A x row).eval
      (-(((A^(2:ℤ)*v^(4:ℤ):Kˣ):K)+(((A^(2:ℤ)*v^(4:ℤ))⁻¹:Kˣ):K))))=
      J.diagram.run J.geometry
        (Syntax.evalScalars ((evalPoly f A u v).comp (algebraMap ℚ Poly))
          (fun q => (J.spec q).eval (evalPoly f A u v)) (Syntax.scalars C)) :=
  Replay.produce_correct J.spec J.table J.arithmetic J.diagram J.geometry P.rows P.binding
    f A u v x hf hx

/-- Unconditional formal correctness for every accepted source job. All pole
conditions follow from the checked arithmetic; no support trace is supplied. -/
theorem Job.Produced.formal {J : Job C} (P : J.Produced) :
    P.rows.map (fun row => (ProductionPolynomial.realize Formal.A Formal.x row).eval
      (-(((Formal.A^(2:ℤ)*Formal.v^(4:ℤ):FormalFieldˣ):FormalField)+
        (((Formal.A^(2:ℤ)*Formal.v^(4:ℤ))⁻¹:FormalFieldˣ):FormalField))))=
      J.diagram.run J.geometry
        (Syntax.evalScalars (formalMap.comp (algebraMap ℚ Poly))
          (fun q => (J.spec q).eval formalMap) (Syntax.scalars C)) := by
  have h := P.correct (algebraMap ℚ FormalField) Formal.A Formal.u Formal.v Formal.x
    (by rw [Formal.eval_eq]; exact IsFractionRing.injective Poly FormalField) Formal.x_character
  simpa only [Formal.eval_eq] using h

structure Options where
  surfaceWrithe : ℤ := 0
  mirror : Bool := false
  slope : Option ℤ := none

/-- Diagram framing is already in the checked moments. It is therefore zero
in the assembly dataset, preventing a second application of that factor. -/
def Options.dataset (O : Options) (rows : List (List ProductionPolynomial.Term)) : Dataset :=
  ⟨rows,0,O.surfaceWrithe,O.mirror,O.slope⟩

structure Request (C : Type*) where
  rank : ℕ
  leading : List ProductionSlides.LeadingUnit
  left : Job C
  right : Job C
  u : Job C
  v : Job C
  leftOptions : Options := {}
  rightOptions : Options := {}
  uOptions : Options := {}
  vOptions : Options := {}

structure Request.Produced (R : Request C) where
  left : R.left.Produced
  right : R.right.Produced
  u : R.u.Produced
  v : R.v.Produced

def Request.run (R : Request C) : Option R.Produced := do
  return ⟨← R.left.run,← R.right.run,← R.u.run,← R.v.run⟩

def Request.Produced.input {R : Request C} (P : R.Produced) : Input where
  rank := R.rank
  leading := R.leading
  left := R.leftOptions.dataset P.left.rows
  right := R.rightOptions.dataset P.right.rows
  u := R.uOptions.dataset P.u.rows
  v := R.vOptions.dataset P.v.rows

/-- Both matrices and all four checked source bindings are returned together.
No client can accidentally assemble different, unchecked column arrays. -/
structure Result (R : Request C) (t x : Kˣ) (ι : K ≃+* K) where
  source : R.Produced
  checked : Checked K t ι
  binding : source.input.build t x ι=some checked

def assemble (R : Request C) (t x : Kˣ) (ι : K ≃+* K) : Option (Result R t x ι) :=
  match R.run with
  | none => none
  | some P =>
    match h : P.input.build t x ι with
    | none => none
    | some checked => some ⟨P,checked,h⟩

/-- The serialized result contains exactly the two matrices from the accepted
slide reducer, with the checked source columns and their framing conventions. -/
def Result.output {R : Request C} {t x : Kˣ} {ι : K ≃+* K} (Z : Result R t x ι) :
    List (List K) × List (List K) :=
  (rowMajor Z.checked.matrices.1,rowMajor Z.checked.matrices.2)

theorem Result.output_entry {R : Request C} {t x : Kˣ} {ι : K ≃+* K}
    (Z : Result R t x ι) (i j : Fin Z.checked.slides.rank) :
    ((Z.output.1.getD i.val []).getD j.val 0=Z.checked.matrices.1 i j) ∧
    ((Z.output.2.getD i.val []).getD j.val 0=Z.checked.matrices.2 i j) := by
  exact ⟨rowMajor_entry _ i j,rowMajor_entry _ i j⟩

end
end JonesRec.SkeinUV.Producer.Certificate
#print axioms JonesRec.SkeinUV.Producer.Certificate.Job.Produced.correct
#print axioms JonesRec.SkeinUV.Producer.Certificate.Result.output_entry
