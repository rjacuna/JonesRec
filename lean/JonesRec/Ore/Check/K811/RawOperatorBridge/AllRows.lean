import JonesRec.Ore.Check.K811.RawOperatorBridge.Action
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row00
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row01
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row02
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row03
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row04
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row05
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row06
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row07
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row08
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row09
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row10
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row11
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row12
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row13

/-! Exact coefficient binding from the unchanged raw certificate to Ahat. -/
namespace JonesRec.Ore.Check.K811.RawOperatorBridge
open JonesRec.Ore.ListPoly Polynomial
open Ann.A811StoredBraidAction

theorem all_coefficient_identities {K : Type*} [Field K] (q Q : K)
    (hq : q ≠ 0) (hQ : Q ≠ 0) (i : Fin 14) :
    (rowZ (rows.getD i.val (0, []))).eval₂
      (eval₂RingHom (Int.castRingHom K) q) Q =
      q ^ (140 : ℤ) * Ann.A811StoredOperator.coefficient q Q i := by
  fin_cases i
  · exact Row00.coefficient_identity q Q hq hQ
  · exact Row01.coefficient_identity q Q hq hQ
  · exact Row02.coefficient_identity q Q hq hQ
  · exact Row03.coefficient_identity q Q hq hQ
  · exact Row04.coefficient_identity q Q hq hQ
  · exact Row05.coefficient_identity q Q hq hQ
  · exact Row06.coefficient_identity q Q hq hQ
  · exact Row07.coefficient_identity q Q hq hQ
  · exact Row08.coefficient_identity q Q hq hQ
  · exact Row09.coefficient_identity q Q hq hQ
  · exact Row10.coefficient_identity q Q hq hQ
  · exact Row11.coefficient_identity q Q hq hQ
  · exact Row12.coefficient_identity q Q hq hQ
  · exact Row13.coefficient_identity q Q hq hQ

/-- The only remaining hypothesis is the actual raw source annihilation.
No finite Jones values, recurrence guesses, or coefficient aliases are assumed. -/
theorem pointwise_of_braid_ann
    (hraw : ∀ n, Ann.A811StoredOperator.action formalQ braidSequence n = 0) :
    PointwiseAnn Jones113.actualSequence :=
  pointwise_of_raw_action (fun n i => all_coefficient_identities formalQ
    (formalQ ^ n) formalQ_ne_zero (pow_ne_zero n formalQ_ne_zero) i) hraw

end JonesRec.Ore.Check.K811.RawOperatorBridge
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.all_coefficient_identities
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.pointwise_of_braid_ann
