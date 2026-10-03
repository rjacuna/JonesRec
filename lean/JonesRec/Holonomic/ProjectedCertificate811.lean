import JonesRec.Holonomic.VerifiedSourceRelations811
import JonesRec.Ore.Check.Ann.A811StoredSourceAction

/-! Assembly for selected finite-source functionals, without a full source
transport matrix. This module does not provide the missing literal certificate.
Pullbacks and the raw readout must be proved independently from local source
identities and genuine finite faces; sampled zeros do not discharge them. -/
namespace JonesRec.Holonomic.ProjectedCertificate811
open JonesRec.Ore.Check.Ann
open scoped Matrix BigOperators
noncomputable section
abbrev Scalar := RatFunc ℚ
abbrev SourceIndex := Fin 1319

/-- Literal coefficient data only. No recurrence, vanishing assertion or full
1319-by-1319 source transport table is a field of the certificate. -/
structure Data where
  frameRows : ActualMomentSource811.Profile
  futureRows : ActualMomentSource811.Profile
  firstIndex : ℕ
  invariantCount : ℕ
  relationCount : ℕ
  targetInvariant : Fin invariantCount
  invariantRows : ℕ → Matrix (Fin invariantCount) SourceIndex Scalar
  pullbackRows : ℕ → Matrix (Fin invariantCount) SourceIndex Scalar
  relations : ℕ → Matrix (Fin relationCount) SourceIndex Scalar
  invariantStep : ℕ → Matrix (Fin invariantCount) (Fin invariantCount) Scalar
  relationCombination : ℕ → Matrix (Fin invariantCount) (Fin relationCount) Scalar
  targetRow : ℕ → SourceIndex → Scalar

def source (c : Data) (n : ℕ) : SourceIndex → Scalar :=
  ActualMomentSource811.source1319 c.frameRows c.futureRows n

theorem actual_relations45 (c : Data) (n : ℕ) :
    VerifiedSourceRelations811.relations45 n *ᵥ source c n = 0 :=
  VerifiedSourceRelations811.actual_source_relations45 c.frameRows c.futureRows n

/-- The actual next-color finite sums equal the selected local pullbacks.
In particular this obligation includes every true endpoint contribution. -/
def ActualPullback (c : Data) : Prop :=
  ∀ n, c.firstIndex ≤ n →
    c.invariantRows (n+1) *ᵥ source c (n+1) = c.pullbackRows n *ᵥ source c n

def CoefficientClosure (c : Data) : Prop :=
  ∀ n, c.firstIndex ≤ n → c.pullbackRows n =
    c.invariantStep n * c.invariantRows n + c.relationCombination n * c.relations n

def ActualRelations (c : Data) : Prop :=
  ∀ n, c.firstIndex ≤ n → c.relations n *ᵥ source c n = 0

/-- Independently assemble the fourteen literal raw coefficients and their
actual shifted finite sums. This is not a supplied residual recurrence. -/
def RawReadout (c : Data) : Prop :=
  ∀ n, c.firstIndex ≤ n →
    A811StoredSourceAction.finiteClearedAction A811StoredBraidAction.formalV n =
      dotProduct (c.targetRow n) (source c n)

/-- Construct the raw row from independently checked shifted physical
readouts, without composing whole source-color matrices. -/
def literalTargetRow (rows : ℕ → Matrix (Fin 14) SourceIndex Scalar)
    (n : ℕ) (j : SourceIndex) : Scalar :=
  ∑ i : Fin 14, A811StoredOperator.clearedCoefficient
    (A811StoredBraidAction.formalV^2) ((A811StoredBraidAction.formalV^n)^2) i * rows n i j

theorem raw_readout_from_shifted_sources (c : Data)
    (rows : ℕ → Matrix (Fin 14) SourceIndex Scalar)
    (hrows : ∀ n, c.firstIndex ≤ n → ∀ i : Fin 14,
      (∑ k3 ∈ Finset.range (n+i.val+1),
        ThirdCoupledSource811.actualCoupled174 A811StoredBraidAction.formalV
          (n+i.val) k3 0) = dotProduct (rows n i) (source c n))
    (ht : ∀ n, c.firstIndex ≤ n → c.targetRow n = literalTargetRow rows n) :
    RawReadout c := by
  intro n hn
  rw [ht n hn]
  unfold A811StoredSourceAction.finiteClearedAction literalTargetRow dotProduct
  simp_rw [hrows n hn]
  simp only [dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

def TargetInclusion (c : Data) : Prop :=
  ∀ n, c.firstIndex ≤ n → c.invariantRows n c.targetInvariant = c.targetRow n

def InitialInvariants (c : Data) : Prop :=
  c.invariantRows c.firstIndex *ᵥ source c c.firstIndex = 0

def PrefixChecks (c : Data) : Prop :=
  ∀ n, n < c.firstIndex →
    A811StoredSourceAction.finiteClearedAction A811StoredBraidAction.formalV n = 0

theorem invariant_zero (c : Data) (hp : ActualPullback c)
    (hc : CoefficientClosure c) (hg : ActualRelations c)
    (hi : InitialInvariants c) (n : ℕ) (hn : c.firstIndex ≤ n) :
    c.invariantRows n *ᵥ source c n = 0 := by
  have ht : ∀ t : ℕ,
      c.invariantRows (c.firstIndex+t) *ᵥ source c (c.firstIndex+t) = 0 := by
    intro t
    induction t with
    | zero => simpa only [InitialInvariants, Nat.add_zero] using hi
    | succ t ih =>
      have h : c.firstIndex ≤ c.firstIndex+t := by omega
      calc
        c.invariantRows (c.firstIndex+(t+1)) *ᵥ source c (c.firstIndex+(t+1)) =
            c.pullbackRows (c.firstIndex+t) *ᵥ source c (c.firstIndex+t) := by
              simpa only [Nat.add_assoc] using hp (c.firstIndex+t) h
        _ = (c.invariantStep (c.firstIndex+t) * c.invariantRows (c.firstIndex+t) +
              c.relationCombination (c.firstIndex+t) * c.relations (c.firstIndex+t)) *ᵥ
                source c (c.firstIndex+t) := by rw [hc (c.firstIndex+t) h]
        _ = 0 := by
          rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ih, hg (c.firstIndex+t) h]
          simp only [Matrix.mulVec_zero, add_zero]
  have heq : c.firstIndex+(n-c.firstIndex) = n := by omega
  simpa only [heq] using ht (n-c.firstIndex)

/-- Conditional assembly for precisely the unchanged stored operator and
actual braid-defined Jones sequence, covering the prefix and every tail index.
No source transport matrix or all-index annihilation premise is required. -/
theorem assemble_ann_all (c : Data) (hp : ActualPullback c)
    (hc : CoefficientClosure c) (hg : ActualRelations c)
    (hr : RawReadout c) (ht : TargetInclusion c)
    (hi : InitialInvariants c) (hb : PrefixChecks c) :
    ∀ n : ℕ, A811StoredOperator.action A811StoredBraidAction.formalQ
      A811StoredBraidAction.braidSequence n = 0 := by
  intro n
  apply (A811StoredSourceAction.braid_action_zero_iff n).mpr
  by_cases hn : c.firstIndex ≤ n
  · rw [hr n hn, ← ht n hn]
    exact congrFun (invariant_zero c hp hc hg hi n hn) c.targetInvariant
  · exact hb n (by omega)

#print axioms actual_relations45
#print axioms raw_readout_from_shifted_sources
#print axioms invariant_zero
#print axioms assemble_ann_all
end
end JonesRec.Holonomic.ProjectedCertificate811
