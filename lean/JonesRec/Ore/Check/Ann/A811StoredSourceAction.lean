import JonesRec.Ore.Check.Ann.A811StoredBraidAction
import JonesRec.Holonomic.ThirdSourceReadout811

/-! The exact fixed raw Ahat acts on the physical coordinate of the actual
coupled source. No rational transport, reduction identity or vanishing
hypothesis is needed to identify its genuine finite-sum target. -/
namespace JonesRec.Ore.Check.Ann.A811StoredSourceAction
open JonesRec.Holonomic
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def finiteClearedAction (v : K) (n : ℕ) : K :=
  ∑ i : Fin 14,
    A811StoredOperator.clearedCoefficient (v^2) ((v^n)^2) i *
      ∑ k3 ∈ Finset.range (n+i.val+1),
        ThirdCoupledSource811.actualCoupled174 v (n+i.val) k3 0

theorem cleared_action_actual_source (v : K) (n : ℕ) :
    A811StoredOperator.clearedAction v (ChannelNetwork811.channelSource v) n =
      finiteClearedAction v n := by
  simp only [A811StoredOperator.clearedAction,finiteClearedAction,
    ThirdSourceReadout811.channel_source_readout]

theorem braid_action_actual_source (n : ℕ) :
    A811StoredOperator.action A811StoredBraidAction.formalQ
      A811StoredBraidAction.braidSequence n =
        A811StoredBraidAction.clearing n *
          finiteClearedAction A811StoredBraidAction.formalV n := by
  rw [A811StoredBraidAction.braid_action_normalization,cleared_action_actual_source]

theorem braid_action_zero_iff (n : ℕ) :
    A811StoredOperator.action A811StoredBraidAction.formalQ
      A811StoredBraidAction.braidSequence n = 0 ↔
        finiteClearedAction A811StoredBraidAction.formalV n = 0 := by
  rw [A811StoredBraidAction.braid_action_eq_zero_iff,cleared_action_actual_source]

#print axioms cleared_action_actual_source
#print axioms braid_action_actual_source
#print axioms braid_action_zero_iff
end
end JonesRec.Ore.Check.Ann.A811StoredSourceAction
