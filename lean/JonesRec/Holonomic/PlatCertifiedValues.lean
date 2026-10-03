import JonesRec.Holonomic.PlatSymbolic
import JonesRec.Recon.Plat.QSound

/-! Reuse the verified plat reconstruction output in symbolic source checks.
The certificate is the equality returned by `Recon.pipeline_sound_qP` (or
its bounded instances), not an assumption that a residual vanishes. -/
namespace JonesRec.Holonomic.PlatSymbolic
open JonesRec.Engine.Plat LaurentPolynomial

/-- A certified integral q-polynomial evaluates to the actual symbolic Jones
value. This adapter is uniform in the plat and color. -/
theorem eval_certified_candidate (P : Engine.Plat) (hP : IsPlatKnot P)
    (hpar : PlatParity P) (n : ℕ) {Q : ℤ[T;T⁻¹]}
    (hQ : Q = Recon.jonesQP P n) :
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (-4 : ℤ)) Q = jones P n := by
  rw [hQ]
  exact (Recon.eval₂_jonesPolyP_eq_jonesQP P hP hpar n
    (Int.castRingHom (RatFunc ℚ))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)).symm

end JonesRec.Holonomic.PlatSymbolic

#print axioms JonesRec.Holonomic.PlatSymbolic.eval_certified_candidate
