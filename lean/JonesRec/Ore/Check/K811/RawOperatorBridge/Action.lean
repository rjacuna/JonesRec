import JonesRec.Ore.Check.K811.RawOperatorBridge.Sequence
import JonesRec.Ore.IntegralPointwiseAction

/-! Transport the raw source identity to the exact pointwise hypothesis of
minimality. Literal coefficient comparisons are explicit inputs to this
assembly lemma and are discharged by the separate bounded row certificates. -/
namespace JonesRec.Ore.Check.K811.RawOperatorBridge
open JonesRec.Ore JonesRec.Ore.ListPoly Polynomial
open Ann.A811StoredBraidAction

theorem pointwise_of_raw_action
    (hrows : ∀ (n : ℕ) (i : Fin 14),
      (rowZ (rows.getD i.val (0, []))).eval₂
        (eval₂RingHom (Int.castRingHom (RatFunc ℚ)) formalQ) (formalQ ^ n) =
        formalQ ^ (140 : ℤ) * Ann.A811StoredOperator.coefficient formalQ (formalQ ^ n) i)
    (hraw : ∀ n, Ann.A811StoredOperator.action formalQ braidSequence n = 0) :
    PointwiseAnn Jones113.actualSequence := by
  intro n
  apply pointwise_of_transcendental_action (Units.mk0 formalQ formalQ_ne_zero)
    formalQ_transcendental Ahat.1 (fun i => rowZ (rows.getD i (0, [])))
    Jones113.actualSequence 14 n
  · intro i hi
    exact coeff_opQ_zero rows i
  · simp only [Units.val_mk0]
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ i : Fin 14, (formalQ ^ (140 : ℤ) *
          Ann.A811StoredOperator.coefficient formalQ (formalQ ^ n) i) *
          braidSequence (n + i.val) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hrows n i, actualSequence_eval]
      _ = formalQ ^ (140 : ℤ) * Ann.A811StoredOperator.action formalQ braidSequence n := by
        rw [Ann.A811StoredOperator.action, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        exact mul_assoc _ _ _
      _ = 0 := by rw [hraw n, mul_zero]

end JonesRec.Ore.Check.K811.RawOperatorBridge
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.pointwise_of_raw_action
