import JonesRec.Recon.LaurentTranscendental
import JonesRec.Ore.Check.Ann.A811StoredBraidAction

/-! The raw source uses q=A^-4. This substitution is faithful, so a proved
symbolic source identity can be transported back to the q-Laurent identity. -/
namespace JonesRec.Ore.Check.K811.RawOperatorBridge
open Ann.A811StoredBraidAction

theorem formalQ_ne_zero : formalQ ≠ 0 := zpow_ne_zero _ formalV_ne_zero

theorem formalQ_transcendental : Transcendental ℚ formalQ := by
  have hx : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
    convert RatFunc.transcendental_X (K := ℚ) using 1
    all_goals exact Subsingleton.elim _ _
  have hv : Transcendental ℚ (formalV^2) :=
    (hx.pow (n := 2) (by norm_num)).pow (n := 2) (by norm_num)
  change Transcendental ℚ (formalV^(-2 : ℤ))
  rw [zpow_neg]
  exact fun h => hv (IsAlgebraic.inv_iff.mp h)

theorem formalQ_laurent_injective :
    Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 formalQ formalQ_ne_zero)) :=
  Recon.eval₂_transcendental_injective _ formalQ_transcendental

end JonesRec.Ore.Check.K811.RawOperatorBridge
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.formalQ_transcendental
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.formalQ_laurent_injective
