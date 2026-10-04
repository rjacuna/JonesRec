import JonesRec.Ore.Check.K811.RawOperatorBridge.FormalParameter
import JonesRec.Holonomic.PlatCertifiedValues
import JonesRec.Ore.Check.K811.Jones113Residual

/-! The sequence in minimality and the actual symbolic braid source agree
under the faithful parameter substitution, uniformly in the color. -/
namespace JonesRec.Ore.Check.K811.RawOperatorBridge
open Ann.A811StoredBraidAction

theorem formalQ_unit : Units.mk0 formalQ formalQ_ne_zero =
    Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (-4 : ℤ) := by
  apply Units.ext
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  change ((RatFunc.X : RatFunc ℚ) ^ (2 : ℕ)) ^ (-2 : ℤ) = RatFunc.X ^ (-4 : ℤ)
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

theorem actualSequence_eval (n : ℕ) :
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 formalQ formalQ_ne_zero) (Jones113.actualSequence n) =
        braidSequence n := by
  rw [formalQ_unit]
  exact Holonomic.PlatSymbolic.eval_certified_candidate PlatSources.p811
    PlatSources.p811_knot Jones113.parity n rfl

end JonesRec.Ore.Check.K811.RawOperatorBridge
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.actualSequence_eval
