import JonesRec.SkeinUV.AffineScalarTransport
import JonesRec.SkeinUV.Twist

namespace JonesRec.SkeinUV.Producer.Affine
open RationalReplay RationalReplay.Wire
noncomputable section

private theorem twist_vector (x y z : Label) :
    ((square z).zip ((square x).zip (square y))).map (fun p => p.1-p.2.1-p.2.2)=
      let q := Twist.delta x y z
      [q.a2,q.b2,q.ab,q.a1,q.b1,q.c0] := by
  simp only [square,List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,
    Twist.delta,Twist.sub,Twist.square]

/-- The accepted affine crossing scalar has the native sign and exponent,
including inverse crossings; no pointwise scalar equality is assumed. -/
theorem twist_spec_eventually (x y z : Label) (positive : Bool) (out : RationalReplay.Expr)
    (admitted : admissible x y z=true) (accepted : twist x y z positive=some out) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      out.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv))=
        Engine.twist (Formal.A:FormalField) (AffineRacah.natAt x av bv)
          (AffineRacah.natAt y av bv) (AffineRacah.natAt z av bv) positive := by
  unfold twist at accepted
  dsimp only at accepted
  rw [twist_vector] at accepted
  dsimp only at accepted
  simp only [List.getD_cons_zero,List.getD_cons_succ,List.take_succ_cons,List.take_zero] at accepted
  split at accepted
  · rename_i hg
    have hq : Twist.AffineAccepted (Twist.delta x y z) := by
      have h := hg.1
      simpa only [Twist.AffineAccepted,List.cons.injEq,and_true] using h
    have he : (Twist.affine (Twist.delta x y z)).AllEven := hg.2.1
    have hp := hg.2.2.1
    have hs := hg.2.2.2
    cases Option.some.inj accepted
    obtain ⟨hx,hy,hz⟩ := admissible_nonnegative x y z admitted
    obtain ⟨B,hB⟩ := chamber_and _ _
      (chamber_and _ _ (Label.nonnegative_in_chamber x hx) (Label.nonnegative_in_chamber y hy))
      (chamber_and _ _ (Label.nonnegative_in_chamber z hz)
        (AffineRacah.triangle_eventually x y z (admissible_triangleAccepted x y z admitted)))
    refine ⟨B,fun bv hb => ?_⟩
    obtain ⟨low,hlow⟩ := hB bv hb
    refine ⟨low,fun av ha => ?_⟩
    obtain ⟨⟨hx,hy⟩,hz,ht⟩ := hlow av ha
    have hnx : (AffineRacah.natAt x av bv:ℤ)=x.evaluate av bv := Int.toNat_of_nonneg hx
    have hny : (AffineRacah.natAt y av bv:ℤ)=y.evaluate av bv := Int.toNat_of_nonneg hy
    have hnz : (AffineRacah.natAt z av bv:ℤ)=z.evaluate av bv := Int.toNat_of_nonneg hz
    have hpar : (sub (x.add y) z).half.evaluate av bv=
        (((AffineRacah.natAt x av bv+AffineRacah.natAt y av bv-AffineRacah.natAt z av bv)/2:ℕ):ℤ) := by
      rw [Label.half_evaluate _ hp]
      simp only [sub,Label.evaluate_add,Label.evaluate_neg]
      have hsum := ht.2.1
      change 0≤(sub (x.add y) z).half.evaluate av bv at hsum
      rw [Label.half_evaluate _ hp] at hsum
      simp only [sub,Label.evaluate_add,Label.evaluate_neg] at hsum
      omega
    have hexp := Twist.exponent_correct x y z hq he av bv
    have heval : (Twist.affine (Twist.delta x y z)).half.evaluate av bv=
        (((AffineRacah.natAt z av bv*(AffineRacah.natAt z av bv+2):ℕ):ℤ)-
          ((AffineRacah.natAt x av bv*(AffineRacah.natAt x av bv+2):ℕ):ℤ)-
          ((AffineRacah.natAt y av bv*(AffineRacah.natAt y av bv+2):ℕ):ℤ))/2 := by
      simpa only [Int.natCast_mul,Int.natCast_add,Nat.cast_ofNat,hnx,hny,hnz] using hexp
    have hsign := Label.sign_specialize (K := FormalField) (sub (x.add y) z).half hs av bv
    rw [hpar] at hsign
    have hinv : ((-1:FormalField)^((sub (x.add y) z).half.c:ℤ))⁻¹=
        (-1:FormalField)^((sub (x.add y) z).half.c:ℤ) := by
      rw [← inv_zpow]; simp
    have hc : (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv))
        (AddMonoidAlgebra.single 0 (-1))=(-1:FormalField) :=
      by simpa only [Expr.eval,map_neg,map_one] using
        AffineExpression.eval_constant (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv) (-1)
    simp only [Twist.affine] at heval
    cases positive <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,Expr.eval,Expr.eval_zpow,AffineExpression.eval_power,
        hc,Label.power_specialize,Units.val_zpow_eq_zpow_val,heval,Engine.twist]
    · rw [mul_inv_rev,hinv,← hsign,zpow_natCast,zpow_neg]
      ring
    · rw [← hsign,zpow_natCast]
  · contradiction

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.twist_spec_eventually
