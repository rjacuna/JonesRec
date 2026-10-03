import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row00
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R0

namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row00
open JonesRec.Recon.LaurentOperatorRowBridge JonesRec.Recon.LaurentOperatorPayload
open JonesRec.Ore.ListPoly Polynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem exact_terms : denseRowTerms row00 =
    shiftTerms 140 (rawTerms 957 144 Ann.A811StoredOperatorRows.R0.groups) := by
  decide +kernel

theorem coefficient_identity {K : Type*} [Field K] (q Q : K)
    (hq : q ≠ 0) (hQ : Q ≠ 0) :
    (rowZ row00).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) q) Q =
      q^(140 : ℤ) * originalValue q Q 957 144 Ann.A811StoredOperatorRows.R0.groups :=
  eval_eq_of_terms_eq q Q hq hQ _ _ _ _ _ exact_terms

end JonesRec.Ore.Check.K811.RawOperatorBridge.Row00
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row00.exact_terms
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row00.coefficient_identity
