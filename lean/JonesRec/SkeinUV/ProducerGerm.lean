import JonesRec.SkeinUV.ProducerSpecialization
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Germ.Basic

/-! Specialization preserves every formal rational identity used by the
producer. Mathlib's localization lift handles arbitrary nested divisions,
including unreachable/zero subexpressions, in the germ of the common chamber. -/
namespace JonesRec.SkeinUV.Producer.Affine
open RationalReplay RationalReplay.Wire Filter
noncomputable section

private def chamber : Filter (ℤ × ℤ) := (atTop : Filter ℤ).curry atTop
private abbrev Values := Germ chamber FormalField
private def atPoint (ba : ℤ × ℤ) : Poly →+* FormalField :=
  evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^ba.2) (Formal.A^ba.1)

private def germEval : Poly →+* Values where
  toFun p := ((fun ba => atPoint ba p) : Values)
  map_zero' := by change ((fun ba => atPoint ba 0) : Values)=0; simp only [map_zero]; rfl
  map_one' := by change ((fun ba => atPoint ba 1) : Values)=1; simp only [map_one]; rfl
  map_add' p q := by
    change ((fun ba => atPoint ba (p+q)) : Values)=_
    simp only [map_add]; rfl
  map_mul' p q := by
    change ((fun ba => atPoint ba (p*q)) : Values)=_
    simp only [map_mul]; rfl

private theorem germEval_unit (y : nonZeroDivisors Poly) : IsUnit (germEval y) := by
  have hy : (y:Poly)≠0 := mem_nonZeroDivisors_iff_ne_zero.mp y.property
  obtain ⟨B,hB⟩ := polynomials_nonzero_eventually [(y:Poly)] (by simpa using hy)
  have he : ∀ᶠ ba in chamber, atPoint ba y≠0 := by
    simp only [chamber,eventually_curry_iff,eventually_atTop]
    exact ⟨B,fun b hb => by
      obtain ⟨low,hlow⟩ := hB b hb
      exact ⟨low,fun a ha => hlow a ha y (by simp)⟩⟩
  refine ⟨⟨germEval y,((fun ba => (atPoint ba y)⁻¹):Values),?_,?_⟩,rfl⟩
  · change ((fun ba => atPoint ba y*(atPoint ba y)⁻¹):Values)=((fun _ : ℤ × ℤ => (1:FormalField)):Values)
    exact Germ.coe_eq.mpr (he.mono (fun _ h => mul_inv_cancel₀ h))
  · change ((fun ba => (atPoint ba y)⁻¹*atPoint ba y):Values)=((fun _ : ℤ × ℤ => (1:FormalField)):Values)
    exact Germ.coe_eq.mpr (he.mono (fun _ h => inv_mul_cancel₀ h))

private def germLift : FormalField →+* Values :=
  IsLocalization.lift (S := FormalField) germEval_unit

private theorem germLift_poly (p : Poly) : germLift (formalMap p)=germEval p :=
  IsLocalization.lift_eq germEval_unit p

private theorem germLift_inv (x : FormalField) : germLift x⁻¹=(germLift x)⁻¹ := by
  by_cases hx : x=0
  · subst x
    simp only [inv_zero,map_zero]
    change ((fun _ : ℤ × ℤ => (0:FormalField)) : Values)=((fun _ : ℤ × ℤ => (0:FormalField)⁻¹):Values)
    simp
  · apply Eq.symm
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul,mul_inv_cancel₀ hx,map_one]

private theorem germLift_eval (e : RationalReplay.Expr) :
    germLift (e.eval formalMap)=((fun ba => e.eval (atPoint ba)):Values) := by
  induction e with
  | constant q => exact germLift_poly _
  | monomial k => exact germLift_poly _
  | add x y hx hy =>
    simp only [RationalReplay.Expr.eval,map_add,hx,hy]
    rfl
  | mul x y hx hy =>
    simp only [RationalReplay.Expr.eval,map_mul,hx,hy]
    rfl
  | inv x hx =>
    simp only [RationalReplay.Expr.eval,germLift_inv,hx]
    rfl
  | neg x hx =>
    simp only [RationalReplay.Expr.eval,map_neg,hx]
    rfl
  | pow x n hx =>
    simp only [RationalReplay.Expr.eval,map_pow,hx]
    rfl

/-- Any equality of formal rational expressions specializes throughout one
derived chamber. No division regularity or injective numerical
specialization is assumed. In particular, an identically zero subexpression
may be inverted: the total-field semantics are preserved. -/
theorem rational_identity_eventually (x y : RationalReplay.Expr)
    (h : x.eval formalMap=y.eval formalMap) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ low : ℤ, ∀ a ≥ low,
      x.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b))=
      y.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b)) := by
  have he : ((fun ba => x.eval (atPoint ba)):Values)=
      ((fun ba => y.eval (atPoint ba)):Values) := by
    rw [← germLift_eval,← germLift_eval,h]
  simpa only [Filter.EventuallyEq,chamber,eventually_curry_iff,eventually_atTop,atPoint] using Germ.coe_eq.mp he

/-- The converse needed for reconstruction: agreement on one cofinal integer
chamber determines the formal rational expression. No finite sample is used. -/
theorem rational_identity_of_eventually (x y : RationalReplay.Expr)
    (h : ∃ B : ℤ, ∀ b ≥ B, ∃ low : ℤ, ∀ a ≥ low,
      x.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b))=
      y.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b))) :
    x.eval formalMap=y.eval formalMap := by
  letI : NeBot chamber := by
    constructor
    intro he
    have hh : ∀ᶠ _ : ℤ × ℤ in chamber, False := by rw [he]; simp
    simp only [chamber,eventually_curry_iff,eventually_atTop] at hh
    obtain ⟨B,hB⟩ := hh
    obtain ⟨low,hLow⟩ := hB B le_rfl
    exact hLow low le_rfl
  apply germLift.injective
  rw [germLift_eval,germLift_eval]
  apply Germ.coe_eq.mpr
  simpa only [Filter.EventuallyEq,chamber,eventually_curry_iff,eventually_atTop,atPoint] using h

/-- Formal equality and equality throughout a cofinal specialization chamber
are equivalent. This permits the native integer TL theorem to be used in
symbolic reconstruction, in the reverse direction as well as forward. -/
theorem rational_identity_iff_eventually (x y : RationalReplay.Expr) :
    x.eval formalMap=y.eval formalMap ↔
      ∃ B : ℤ, ∀ b ≥ B, ∃ low : ℤ, ∀ a ≥ low,
        x.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b))=
        y.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b)) :=
  ⟨rational_identity_eventually x y,rational_identity_of_eventually x y⟩

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.rational_identity_eventually

#print axioms JonesRec.SkeinUV.Producer.Affine.rational_identity_of_eventually
