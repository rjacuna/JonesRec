import JonesRec.SkeinUV.AffineSyntaxSupport
import JonesRec.SkeinUV.ProducerGerm

namespace JonesRec.SkeinUV.Producer.Affine
open RationalReplay RationalReplay.Wire
noncomputable section

private theorem fraction_identity_eventually (p : Wire.Fraction) (e : RationalReplay.Expr)
    (h : p.decode.eval formalMap=e.eval formalMap) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      p.decode.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv))=
        e.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv)) := by
  have hh : (Certificate.fractionExpression p).eval formalMap=e.eval formalMap := by
    rwa [Certificate.fractionExpression_eval]
  simpa only [Certificate.fractionExpression_eval] using rational_identity_eventually _ _ hh

/-- Checked replay interpreted with native scalars. Zero multiplication skips
only a factor already proved irrelevant, so no certificate is demanded for
an unreachable atom. Support is a geometric predicate, not scalar equality. -/
theorem replay_native_eventually (color root : Label) (bounds : BoundsTable)
    (table : Syntax.Query Label → Option Wire.Certificate)
    (arithmetic : Syntax.Expr Label → Option Wire.Fraction)
    (e : Syntax.Expr Label) (out : Wire.Fraction)
    (support : ExpressionSupported e)
    (accepted : Replay.eval (fun q => (spec color root bounds q).getD (.constant 0))
      (checkedTable color root bounds table) arithmetic e=some out) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      out.decode.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv))=
        e.eval (algebraMap ℚ FormalField) (queryValue
          (liftScalars (fun l => AffineRacah.natAt l av bv)
            (nativeScalars (Formal.A:FormalField) (AffineRacah.natAt color av bv) (AffineRacah.natAt root av bv)))) := by
  let specs := fun q => (spec color root bounds q).getD (.constant 0)
  let checked := checkedTable color root bounds table
  have injective : Function.Injective (formalMap : Poly →+* FormalField) := IsFractionRing.injective Poly FormalField
  change Replay.eval specs checked arithmetic e=some out at accepted
  induction e generalizing out with
  | constant q =>
    simp only [Replay.eval,Option.some.injEq] at accepted
    subst out
    refine ⟨0,fun bv _ => ⟨0,fun av _ => ?_⟩⟩
    simp only [Wire.decode_constant,RationalReplay.Fraction.eval,RationalReplay.Fraction.constant,
      map_one,div_one,Syntax.Expr.eval]
    exact AffineExpression.eval_constant (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv) q
  | atom q =>
    cases ht : checked q with
    | none => simp [Replay.eval,ht] at accepted
    | some c =>
      by_cases hc : c.checkAgainst (specs q)=true
      · simp [Replay.eval,ht,hc] at accepted
        subst out
        exact checked_query_eventually color root bounds table q c support ht
      · simp [Replay.eval,ht,hc] at accepted
  | add x y ix iy =>
    cases hx : Replay.eval specs checked arithmetic x with
    | none => simp [Replay.eval,hx] at accepted
    | some a =>
      cases hy : Replay.eval specs checked arithmetic y with
      | none => simp [Replay.eval,hx,hy] at accepted
      | some b =>
        simp [Replay.eval,hx,hy] at accepted
        have ha := (Replay.eval_sound specs checked arithmetic x a hx formalMap injective).1
        have hb := (Replay.eval_sound specs checked arithmetic y b hy formalMap injective).1
        have he := (Replay.normalize_sound _ _ _ accepted formalMap injective).2.2
        have hformal : out.decode.eval formalMap=(Expr.add (Certificate.fractionExpression a)
            (Certificate.fractionExpression b)).eval formalMap := by
          rw [he,Wire.decode_add,RationalReplay.eval_add _ _ formalMap ha hb]
          simp [Expr.eval,Certificate.fractionExpression_eval]
        obtain ⟨B,hB⟩ := chamber_and _ _ (fraction_identity_eventually out _ hformal)
          (chamber_and _ _ (ix a support.1 hx) (iy b support.2 hy))
        refine ⟨B,fun bv hbv => ?_⟩
        obtain ⟨low,hlow⟩ := hB bv hbv
        refine ⟨low,fun av hav => ?_⟩
        rw [(hlow av hav).1]
        simp only [Expr.eval,Certificate.fractionExpression_eval,(hlow av hav).2.1,(hlow av hav).2.2,Syntax.Expr.eval]
  | mul x y ix iy =>
    cases hx : Replay.eval specs checked arithmetic x with
    | none => simp [Replay.eval,hx] at accepted
    | some a =>
      by_cases hz : Replay.zero a=true
      · simp [Replay.eval,hx,hz] at accepted
        subst out
        obtain ⟨B,hB⟩ := ix a support.1 hx
        refine ⟨B,fun bv hbv => ?_⟩
        obtain ⟨low,hlow⟩ := hB bv hbv
        refine ⟨low,fun av hav => ?_⟩
        have he := Replay.zero_eval a (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv)) hz
        rw [hlow av hav] at he
        simp [Syntax.Expr.eval,he,Wire.decode_constant,RationalReplay.Fraction.constant,RationalReplay.Fraction.eval]
      · cases hy : Replay.eval specs checked arithmetic y with
        | none => simp [Replay.eval,hx,hy,hz] at accepted
        | some b =>
          have hn : Replay.normalize (arithmetic (.mul x y)) (a.mul b)=some out := by
            simpa [Replay.eval,hx,hy,hz] using accepted
          have he := (Replay.normalize_sound _ _ _ hn formalMap injective).2.2
          have hformal : out.decode.eval formalMap=(Expr.mul (Certificate.fractionExpression a)
              (Certificate.fractionExpression b)).eval formalMap := by
            rw [he,Wire.decode_mul,RationalReplay.eval_mul]
            simp [Expr.eval,Certificate.fractionExpression_eval]
          obtain ⟨B,hB⟩ := chamber_and _ _ (fraction_identity_eventually out _ hformal)
            (chamber_and _ _ (ix a support.1 hx) (iy b support.2 hy))
          refine ⟨B,fun bv hbv => ?_⟩
          obtain ⟨low,hlow⟩ := hB bv hbv
          refine ⟨low,fun av hav => ?_⟩
          rw [(hlow av hav).1]
          simp only [Expr.eval,Certificate.fractionExpression_eval,(hlow av hav).2.1,(hlow av hav).2.2,Syntax.Expr.eval]
  | pow x n ix =>
    by_cases hn : n=0
    · subst n
      simp [Replay.eval] at accepted
      subst out
      exact ⟨0,fun _ _ => ⟨0,fun _ _ => by
        simp [Syntax.Expr.eval,Wire.decode_constant,RationalReplay.Fraction.eval,RationalReplay.Fraction.constant,← AddMonoidAlgebra.one_def]⟩⟩
    · cases hx : Replay.eval specs checked arithmetic x with
      | none => simp [Replay.eval,hn,hx] at accepted
      | some a =>
        have haccept : Replay.normalize (arithmetic (.pow x n)) (a.pow n)=some out := by
          simpa [Replay.eval,hn,hx] using accepted
        have he := (Replay.normalize_sound _ _ _ haccept formalMap injective).2.2
        have hformal : out.decode.eval formalMap=(Expr.pow (Certificate.fractionExpression a) n).eval formalMap := by
          rw [he,Replay.decode_pow]
          simp [RationalReplay.Fraction.eval,Expr.eval,Certificate.fractionExpression_eval,div_pow]
        obtain ⟨B,hB⟩ := chamber_and _ _ (fraction_identity_eventually out _ hformal) (ix a support hx)
        refine ⟨B,fun bv hbv => ?_⟩
        obtain ⟨low,hlow⟩ := hB bv hbv
        refine ⟨low,fun av hav => ?_⟩
        rw [(hlow av hav).1]
        simp only [Expr.eval,Certificate.fractionExpression_eval,(hlow av hav).2,Syntax.Expr.eval]

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.replay_native_eventually
