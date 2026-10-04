import JonesRec.Holonomic.ProjectedCertificate811

/-! Denominator-cleared closure assembly. Elimination pivots are not guards
at individual colors: only the final cleared leading scalar must be nonzero
on the propagation range. Actual source relations and pullbacks stay explicit. -/
namespace JonesRec.Holonomic.ProjectedCertificate811
open JonesRec.Ore.Check.Ann
open scoped Matrix BigOperators
noncomputable section

def ClearedCoefficientClosure (c : Data) (d : ℕ → Scalar) : Prop :=
  ∀ n, c.firstIndex ≤ n → d n • c.pullbackRows n =
    c.invariantStep n * c.invariantRows n + c.relationCombination n * c.relations n

theorem cleared_invariant_zero (c : Data) (d : ℕ → Scalar)
    (hp : ActualPullback c) (hc : ClearedCoefficientClosure c d)
    (hd : ∀ n, c.firstIndex ≤ n → d n ≠ 0)
    (hg : ActualRelations c) (hi : InitialInvariants c)
    (n : ℕ) (hn : c.firstIndex ≤ n) :
    c.invariantRows n *ᵥ source c n = 0 := by
  have ht : ∀ t : ℕ,
      c.invariantRows (c.firstIndex+t) *ᵥ source c (c.firstIndex+t) = 0 := by
    intro t
    induction t with
    | zero => simpa only [InitialInvariants, Nat.add_zero] using hi
    | succ t ih =>
      have h : c.firstIndex ≤ c.firstIndex+t := by omega
      have hz : d (c.firstIndex+t) •
          (c.pullbackRows (c.firstIndex+t) *ᵥ source c (c.firstIndex+t)) = 0 := by
        rw [← Matrix.smul_mulVec, hc (c.firstIndex+t) h, Matrix.add_mulVec,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih, hg (c.firstIndex+t) h]
        simp only [Matrix.mulVec_zero, add_zero]
      have hz' : c.pullbackRows (c.firstIndex+t) *ᵥ source c (c.firstIndex+t) = 0 :=
        (smul_eq_zero.mp hz).resolve_left (hd (c.firstIndex+t) h)
      simpa only [Nat.add_assoc] using (hp (c.firstIndex+t) h).trans hz'
  have heq : c.firstIndex+(n-c.firstIndex) = n := by omega
  simpa only [heq] using ht (n-c.firstIndex)

theorem assemble_cleared_ann_all (c : Data) (d : ℕ → Scalar)
    (hp : ActualPullback c) (hc : ClearedCoefficientClosure c d)
    (hd : ∀ n, c.firstIndex ≤ n → d n ≠ 0)
    (hg : ActualRelations c) (hr : RawReadout c) (ht : TargetInclusion c)
    (hi : InitialInvariants c) (hb : PrefixChecks c) :
    ∀ n : ℕ, A811StoredOperator.action A811StoredBraidAction.formalQ
      A811StoredBraidAction.braidSequence n = 0 := by
  intro n
  apply (A811StoredSourceAction.braid_action_zero_iff n).mpr
  by_cases hn : c.firstIndex ≤ n
  · rw [hr n hn, ← ht n hn]
    exact congrFun (cleared_invariant_zero c d hp hc hd hg hi n hn) c.targetInvariant
  · exact hb n (by omega)

end
end JonesRec.Holonomic.ProjectedCertificate811
#print axioms JonesRec.Holonomic.ProjectedCertificate811.cleared_invariant_zero
#print axioms JonesRec.Holonomic.ProjectedCertificate811.assemble_cleared_ann_all
