import JonesRec.SkeinUV.AffineNormTransport
import JonesRec.SkeinUV.AffineTwistTransport
import JonesRec.SkeinUV.ColourTransport

namespace JonesRec.SkeinUV.Producer.Affine
open AffineNorm RationalReplay RationalReplay.Wire
noncomputable section

def QuerySupported : Syntax.Query Label → Prop
  | .recouple a b i c d j => admissible a b i=true ∧ admissible c d i=true ∧
      admissible a d j=true ∧ admissible b c j=true
  | .twist a b c _ => admissible a b c=true
  | .delta a => a.LexNonnegative
  | .norm _ _ _ _ => True
  | .eigen a => a.LexNonnegative
  | .frame _ => True

def queryValue {K : Type*} (s : Scalars Label K) : Syntax.Query Label → K
  | .recouple a b i c d j => s.recouple a b i c d j
  | .twist a b c sign => s.twist a b c sign
  | .delta a => s.delta a
  | .norm cs ns p n => s.norm cs ns p n
  | .eigen a => s.eigen a
  | .frame f => s.frame f

private theorem checked_spec (a root : Label) (bounds : BoundsTable)
    (table : Syntax.Query Label → Option Wire.Certificate) (q : Syntax.Query Label)
    (report : Wire.Certificate) (accepted : checkedTable a root bounds table q=some report) :
    ∃ e, spec a root bounds q=some e ∧ report.checkAgainst e=true := by
  cases he : spec a root bounds q with
  | none => simp [checkedTable,he] at accepted
  | some e =>
    cases ht : table q with
    | none => simp [checkedTable,he,ht] at accepted
    | some c =>
      by_cases hc : c.checkAgainst e=true
      · simp [checkedTable,he,ht,hc] at accepted
        subst report
        exact ⟨e,rfl,hc⟩
      · simp [checkedTable,he,ht,hc] at accepted

private theorem delta_spec_eventually (x : Label) (out : RationalReplay.Expr)
    (hx : x.LexNonnegative) (accepted : counter (Program.delta x)=some out) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      out.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv))=
        Engine.loop (Formal.A:FormalField) (AffineRacah.natAt x av bv) := by
  obtain ⟨B,hB⟩ := chamber_and _ _ (counter_spec_eventually _ _ accepted) (Label.nonnegative_in_chamber x hx)
  refine ⟨B,fun bv hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB bv hb
  refine ⟨low,fun av ha => ?_⟩
  rw [(hlow av ha).1]
  exact Program.delta_eval x Formal.A av bv _ (Int.toNat_of_nonneg (hlow av ha).2).symm
    formal_factorial_nonzero formal_quantum_denominator_nonzero

private theorem eigen_spec_eventually (x : Label) (hx : x.LexNonnegative) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      (Expr.neg (.add (AffineExpression.power ((x.add x).add (Label.constant 2)))
        (.inv (AffineExpression.power ((x.add x).add (Label.constant 2)))))).eval
        (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv))=
        -Engine.casimir (Formal.A:FormalField) (AffineRacah.natAt x av bv) := by
  obtain ⟨B,hB⟩ := Label.nonnegative_in_chamber x hx
  refine ⟨B,fun bv hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB bv hb
  refine ⟨low,fun av ha => ?_⟩
  have hn : (AffineRacah.natAt x av bv:ℤ)=x.evaluate av bv := Int.toNat_of_nonneg (hlow av ha)
  simp only [Expr.eval,AffineExpression.eval_power,Label.power_specialize,Units.val_zpow_eq_zpow_val,
    Label.evaluate_add,Label.evaluate_constant,Engine.casimir,Int.natCast_add,Int.natCast_mul,Nat.cast_ofNat,hn,zpow_neg]
  congr 3 <;> congr 1 <;> omega

/-- Every supported primitive accepted by the actual source checker has its
native scalar value in a derived common chamber. -/
theorem checked_query_eventually (a root : Label) (bounds : BoundsTable)
    (table : Syntax.Query Label → Option Wire.Certificate) (q : Syntax.Query Label)
    (report : Wire.Certificate) (support : QuerySupported q)
    (accepted : checkedTable a root bounds table q=some report) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      report.report.decode.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv))=
        queryValue (liftScalars (fun l => AffineRacah.natAt l av bv)
          (nativeScalars (Formal.A:FormalField) (AffineRacah.natAt a av bv) (AffineRacah.natAt root av bv))) q := by
  cases q with
  | recouple x y i c d j => exact checked_supported_recouple a root bounds table x y i c d j report support accepted
  | norm cs ns p n => exact checked_norm_eventually a root bounds table cs ns p n report accepted
  | twist x y z sign =>
    obtain ⟨e,he,hcheck⟩ := checked_spec a root bounds table _ report accepted
    have hs : twist x y z sign=some e := he
    obtain ⟨B,hB⟩ := chamber_and _ _ (certificate_checked_eventually report e hcheck)
      (twist_spec_eventually x y z sign e support hs)
    refine ⟨B,fun bv hb => ?_⟩
    obtain ⟨low,hlow⟩ := hB bv hb
    exact ⟨low,fun av ha => (hlow av ha).1.trans (hlow av ha).2⟩
  | delta x =>
    obtain ⟨e,he,hcheck⟩ := checked_spec a root bounds table _ report accepted
    obtain ⟨B,hB⟩ := chamber_and _ _ (certificate_checked_eventually report e hcheck)
      (delta_spec_eventually x e support he)
    refine ⟨B,fun bv hb => ?_⟩
    obtain ⟨low,hlow⟩ := hB bv hb
    exact ⟨low,fun av ha => (hlow av ha).1.trans (hlow av ha).2⟩
  | eigen x =>
    obtain ⟨e,he,hcheck⟩ := checked_spec a root bounds table _ report accepted
    simp only [spec,Option.some.injEq] at he
    subst e
    obtain ⟨B,hB⟩ := chamber_and _ _ (certificate_checked_eventually report _ hcheck)
      (eigen_spec_eventually x support)
    refine ⟨B,fun bv hb => ?_⟩
    obtain ⟨low,hlow⟩ := hB bv hb
    exact ⟨low,fun av ha => (hlow av ha).1.trans (hlow av ha).2⟩
  | frame n =>
    obtain ⟨e,he,hcheck⟩ := checked_spec a root bounds table _ report accepted
    simp only [spec,Option.some.injEq] at he
    subst e
    obtain ⟨B,hB⟩ := certificate_checked_eventually report _ hcheck
    refine ⟨B,fun bv hb => ?_⟩
    obtain ⟨low,hlow⟩ := hB bv hb
    refine ⟨low,fun av ha => ?_⟩
    rw [hlow av ha]
    change ((Expr.neg (NativeExpression.power 3)).zpow n).eval _= _
    simp [Expr.eval_zpow,Expr.eval,NativeExpression.eval_power,queryValue,liftScalars,nativeScalars,zpow_ofNat]

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.checked_query_eventually
