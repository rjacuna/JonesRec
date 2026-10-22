import JonesRec.SkeinUV.ProducerGerm

/-! Automatic specialization of every column returned by the complete
checked producer, including zero pruning, fusion, descent and serialization.
The remaining affine-to-native obligation is control/support transport. -/
namespace JonesRec.SkeinUV.Producer.Affine
open RationalReplay RationalReplay.Wire
noncomputable section

def syntaxExpression {C : Type*} (spec : Syntax.Query C → RationalReplay.Expr) :
    Syntax.Expr C → RationalReplay.Expr
  | .constant q => .constant q
  | .atom q => spec q
  | .add x y => .add (syntaxExpression spec x) (syntaxExpression spec y)
  | .mul x y => .mul (syntaxExpression spec x) (syntaxExpression spec y)
  | .pow x n => .pow (syntaxExpression spec x) n

theorem syntaxExpression_eval {C K : Type*} [Field K] (spec : Syntax.Query C → RationalReplay.Expr)
    (e : Syntax.Expr C) (f : Poly →+* K) :
    (syntaxExpression spec e).eval f=
      e.eval (f.comp (algebraMap ℚ Poly)) (fun q => (spec q).eval f) := by
  induction e <;> simp_all [syntaxExpression,RationalReplay.Expr.eval,Syntax.Expr.eval]
  rename_i q
  have hq : AddMonoidAlgebra.single (0:RationalReplay.Key) q=algebraMap ℚ Poly q := by
    simp [AddMonoidAlgebra.coe_algebraMap]
  rw [hq]
  simpa only [RingHom.comp_apply,Rat.cast_id] using
    map_ratCast (f.comp (algebraMap ℚ Poly)) q

def xExpression : RationalReplay.Expr :=
  .neg (.add (.monomial (2,2,0)) (.inv (.monomial (2,2,0))))
def yExpression : RationalReplay.Expr :=
  .neg (.add (.monomial (2,0,4)) (.inv (.monomial (2,0,4))))
def termExpression (m : ProductionPolynomial.Term) : RationalReplay.Expr :=
  .mul (.mul (.mul (.constant m.coefficient) (.monomial (m.a,0,0)))
    (xExpression.zpow (m.b+m.bp))) (.pow yExpression m.y)
def rowExpression (row : List ProductionPolynomial.Term) : RationalReplay.Expr :=
  RationalReplay.Expr.sum (row.map termExpression)

private theorem xExpression_formal : xExpression.eval formalMap=(Formal.x:FormalField) := by
  rw [← Formal.eval_eq,Formal.x_character]
  simp [xExpression,RationalReplay.Expr.eval,evalPoly,AddMonoidAlgebra.liftNCRingHom_single,
    powers,Units.val_mul,Units.val_zpow_eq_zpow_val]

private theorem yExpression_formal : yExpression.eval formalMap=
    -(((Formal.A^(2:ℤ)*Formal.v^(4:ℤ):FormalFieldˣ):FormalField)+
      (((Formal.A^(2:ℤ)*Formal.v^(4:ℤ))⁻¹:FormalFieldˣ):FormalField)) := by
  rw [← Formal.eval_eq]
  simp [yExpression,RationalReplay.Expr.eval,evalPoly,AddMonoidAlgebra.liftNCRingHom_single,
    powers,Units.val_mul,Units.val_zpow_eq_zpow_val]

theorem rowExpression_formal (row : List ProductionPolynomial.Term) :
    (rowExpression row).eval formalMap=
      (ProductionPolynomial.realize Formal.A Formal.x row).eval
        (-(((Formal.A^(2:ℤ)*Formal.v^(4:ℤ):FormalFieldˣ):FormalField)+
          (((Formal.A^(2:ℤ)*Formal.v^(4:ℤ))⁻¹:FormalFieldˣ):FormalField))) := by
  simp only [rowExpression,RationalReplay.Expr.eval_sum,List.map_map,Function.comp_def,
    ProductionPolynomial.realize]
  change _ = (Polynomial.evalRingHom _) _
  rw [map_list_sum]
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  simp only [termExpression,RationalReplay.Expr.eval,RationalReplay.Expr.eval_zpow,
    xExpression_formal,yExpression_formal,ProductionPolynomial.Term.value,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  rw [← Formal.eval_eq]
  simp [evalPoly,AddMonoidAlgebra.liftNCRingHom_single,powers,Units.val_zpow_eq_zpow_val]

theorem rational_identities_eventually (xs ys : List RationalReplay.Expr)
    (h : xs.map (fun e => e.eval formalMap)=ys.map (fun e => e.eval formalMap)) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ low : ℤ, ∀ a ≥ low,
      xs.map (fun e => e.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b)))=
      ys.map (fun e => e.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b))) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨0,fun _ _ => ⟨0,fun _ _ => rfl⟩⟩
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨hhead,htail⟩ := List.cons.inj h
      obtain ⟨B,hB⟩ := chamber_and _ _ (rational_identity_eventually x y hhead) (ih ys htail)
      refine ⟨B,fun b hb => ?_⟩
      obtain ⟨low,hlow⟩ := hB b hb
      exact ⟨low,fun a ha => by simp only [List.map_cons,(hlow a ha).1,(hlow a ha).2]⟩

/-- The checked source output specializes through the entire column producer.
No scalar table equality, pole premise, Trace, or intermediate dictionary is
supplied. Both the output rows and the circuit come from the accepted job. -/
theorem produced_columns_specialize {C : Type*} [DecidableEq C]
    {J : Certificate.Job C} (P : J.Produced) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ low : ℤ, ∀ a ≥ low,
      P.rows.map (fun row => (rowExpression row).eval
        (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b)))=
      J.diagram.run J.geometry
        (Syntax.evalScalars ((evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b)).comp
          (algebraMap ℚ Poly)) (fun q => (J.spec q).eval
            (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b))) (Syntax.scalars C)) := by
  have hformal : (P.rows.map rowExpression).map (fun e => e.eval formalMap)=
      ((J.diagram.circuit J.geometry).map (syntaxExpression J.spec)).map (fun e => e.eval formalMap) := by
    simp only [List.map_map,Function.comp_def,syntaxExpression_eval,rowExpression_formal]
    rw [P.formal]
    exact (Syntax.columns_eval _ _ _ _ _ _ _ _ _ _ _ _).symm
  obtain ⟨B,hB⟩ := rational_identities_eventually _ _ hformal
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB b hb
  refine ⟨low,fun a ha => ?_⟩
  have h := hlow a ha
  simp only [List.map_map,Function.comp_def,syntaxExpression_eval] at h
  rw [h]
  exact Syntax.columns_eval _ _ _ _ _ _ _ _ _ _ _ _

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.produced_columns_specialize
