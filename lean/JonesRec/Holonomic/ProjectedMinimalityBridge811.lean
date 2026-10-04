import JonesRec.Holonomic.ProjectedClearedCertificate811
import JonesRec.Ore.Check.K811.RawOperatorBridge.AllRows

/-! Consume the already kernel-bound raw/normalized coefficient tables.
The only certificate premises below are the existing concrete source assembly
obligations. No coefficient equality or sequence-image equality is supplied. -/
namespace JonesRec.Holonomic.ProjectedCertificate811
open JonesRec.Ore.Check
open JonesRec.Ore.ListPoly Polynomial
open scoped BigOperators
noncomputable section

/-- The documented monomial normalization, for every field and sequence. -/
theorem normalized_action_eq_raw {K : Type*} [Field K] (q : K) (hq : q ≠ 0)
    (F : ℕ → K) (n : ℕ) :
    (∑ i : Fin 14, (rowZ (K811.rows.getD i.val (0, []))).eval₂
      (eval₂RingHom (Int.castRingHom K) q) (q^n) * F (n+i.val)) =
      q^(140 : ℤ) * Ann.A811StoredOperator.action q F n := by
  simp only [K811.RawOperatorBridge.all_coefficient_identities q (q^n) hq
    (pow_ne_zero n hq)]
  rw [Ann.A811StoredOperator.action, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_assoc _ _ _

/-- Final consumer of a completed cleared source certificate: the exact
all-index hypothesis used by the existing minimality theorems. -/
theorem pointwise_of_cleared_certificate (c : Data) (d : ℕ → Scalar)
    (hp : ActualPullback c) (hc : ClearedCoefficientClosure c d)
    (hd : ∀ n, c.firstIndex ≤ n → d n ≠ 0)
    (hg : ActualRelations c) (hr : RawReadout c) (ht : TargetInclusion c)
    (hi : InitialInvariants c) (hb : PrefixChecks c) :
    K811.PointwiseAnn K811.Jones113.actualSequence :=
  K811.RawOperatorBridge.pointwise_of_braid_ann
    (assemble_cleared_ann_all c d hp hc hd hg hr ht hi hb)

end
end JonesRec.Holonomic.ProjectedCertificate811
#print axioms JonesRec.Holonomic.ProjectedCertificate811.normalized_action_eq_raw
#print axioms JonesRec.Holonomic.ProjectedCertificate811.pointwise_of_cleared_certificate
