import JonesRec.SkeinUV.ProducerCertificate
import JonesRec.SkeinUV.DescentSerialization

/-! The accepted whole producer feeds its own checked rational functions into
character descent. The serialized columns are computed here, never supplied
as a semantic-equality premise. -/
namespace JonesRec.SkeinUV.Producer.Certificate
open RationalReplay RationalReplay.Wire
open CharacterDescent
noncomputable section
variable {C K : Type*} [DecidableEq C] [Field K]

theorem rawValue_eval (p : Poly) (f : ℚ →+* K) (A u v : Kˣ) :
    LaurentDictionary.rawValue f p.coeff A u v=evalPoly f A u v p := by
  simp [LaurentDictionary.rawValue,evalPoly,AddMonoidAlgebra.liftNCRingHom,
    AddMonoidAlgebra.liftNC,Finsupp.liftAddHom_apply,powers,WeylDictionary.monomial,Function.comp_def]

def descend (c : Wire.Certificate) : Option (List ProductionPolynomial.Term) :=
  (ProductionDescent.output c.report.decode.numerator.coeff c.report.decode.denominator.coeff).map
    ProductionDescent.terms

theorem descend_correct (c : Wire.Certificate) (rows : List ProductionPolynomial.Term)
    (h : descend c=some rows) (f : ℚ →+* K) (A u v x : Kˣ)
    (hx : (x:K) = -(((A^(2:ℤ)*u^(2:ℤ):Kˣ):K)+(((A^(2:ℤ)*u^(2:ℤ))⁻¹:Kˣ):K))) :
    (ProductionPolynomial.realize A x rows).eval
      (-(((A^(2:ℤ)*v^(4:ℤ):Kˣ):K)+(((A^(2:ℤ)*v^(4:ℤ))⁻¹:Kˣ):K))) =
      c.report.decode.eval (evalPoly f A u v) := by
  obtain ⟨out,hout,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [ProductionDescent.output_terms_correct hout f A u v x hx]
  rw [rawValue_eval,rawValue_eval]
  rfl

/-- All reported moments must pass the complete circuit check and descent. -/
def produce (spec : Syntax.Query C → RationalReplay.Expr)
    (table : Syntax.Query C → Option Wire.Certificate) (D : Diagram C) (g : Geometry C)
    (reports : List Wire.Certificate) : Option (List (List ProductionPolynomial.Term)) :=
  if check spec table D g reports then reports.mapM descend else none

theorem mapM_values {α β γ : Type*} (xs : List α) (ys : List β) (f : α → Option β)
    (h : xs.mapM f=some ys) (value : β → γ) (reference : α → γ)
    (hs : ∀ a b, f a=some b → value b=reference a) :
    ys.map value=xs.map reference := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons,hx] at h
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons,hx,ht] at h
      | some tail =>
        simp [List.mapM_cons,hx,ht] at h
        subst ys
        simp only [List.map_cons]
        rw [hs x y hx,ih tail ht]

theorem produce_correct (spec : Syntax.Query C → RationalReplay.Expr)
    (table : Syntax.Query C → Option Wire.Certificate) (D : Diagram C) (g : Geometry C)
    (reports : List Wire.Certificate) (rows : List (List ProductionPolynomial.Term))
    (h : produce spec table D g reports=some rows)
    (f : ℚ →+* K) (A u v x : Kˣ)
    (hx : (x:K) = -(((A^(2:ℤ)*u^(2:ℤ):Kˣ):K)+(((A^(2:ℤ)*u^(2:ℤ))⁻¹:Kˣ):K)))
    (regular : ∀ q c, table q=some c → c.checkAgainst (spec q)=true →
      c.RegularAt (evalPoly f A u v))
    (hr : ∀ c ∈ reports, c.RegularAt (evalPoly f A u v)) :
    rows.map (fun row => (ProductionPolynomial.realize A x row).eval
      (-(((A^(2:ℤ)*v^(4:ℤ):Kˣ):K)+(((A^(2:ℤ)*v^(4:ℤ))⁻¹:Kˣ):K))))=
      D.run g (Syntax.evalScalars ((evalPoly f A u v).comp (algebraMap ℚ Poly))
        (fun q => (spec q).eval (evalPoly f A u v)) (Syntax.scalars C)) := by
  unfold produce at h
  split at h
  next hc =>
    rw [mapM_values reports rows descend h _ _ (fun c row hd => descend_correct c row hd f A u v x hx)]
    exact check_sound spec table D g reports hc (evalPoly f A u v) regular hr
  next hc => simp at h

end
end JonesRec.SkeinUV.Producer.Certificate
#print axioms JonesRec.SkeinUV.Producer.Certificate.produce_correct
