import JonesRec.Ore.Check.Ann.A811StoredOperator
import JonesRec.Holonomic.ChannelNetwork811

/-! Bind the unchanged stored operator to the actual braid-defined sequence.
The source index n is the representation of dimension n+1, so Q acts by
q^n and every E offset is n+r.  Monomial clearing is reversible.  These
identities make no annihilation assertion and require no sample hypothesis. -/
namespace JonesRec.Ore.Check.Ann.A811StoredBraidAction
open JonesRec.Holonomic
noncomputable section

def formalV : RatFunc ℚ := RatFunc.X^2
def formalQ : RatFunc ℚ := formalV^(-2 : ℤ)
def braidSequence (n : ℕ) : RatFunc ℚ := PlatSymbolic.jones PlatSources.p811 n
def clearing (n : ℕ) : RatFunc ℚ :=
  formalV^(-2*(A811StoredOperator.maxE : ℤ))*
    (formalV^n)^(-2*(A811StoredOperator.maxJ : ℤ))

theorem formalV_ne_zero : formalV ≠ 0 := pow_ne_zero 2 RatFunc.X_ne_zero

theorem source_sequence : braidSequence = ChannelNetwork811.channelSource formalV := by
  funext n
  exact ChannelNetwork811.jones_channel_source n

theorem clearing_ne_zero (n : ℕ) : clearing n ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ formalV_ne_zero)
    (zpow_ne_zero _ (pow_ne_zero n formalV_ne_zero))

theorem braid_action_normalization (n : ℕ) :
    A811StoredOperator.action formalQ braidSequence n =
      clearing n * A811StoredOperator.clearedAction formalV
        (ChannelNetwork811.channelSource formalV) n := by
  unfold formalQ clearing
  rw [A811StoredOperator.action_normalization formalV formalV_ne_zero,source_sequence]

theorem braid_action_eq_zero_iff (n : ℕ) :
    A811StoredOperator.action formalQ braidSequence n = 0 ↔
      A811StoredOperator.clearedAction formalV (ChannelNetwork811.channelSource formalV) n = 0 := by
  rw [braid_action_normalization]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (clearing_ne_zero n)
  · intro h
    rw [h,mul_zero]

theorem braid_ann_all_iff :
    (∀ n : ℕ, A811StoredOperator.action formalQ braidSequence n = 0) ↔
      (∀ n : ℕ, A811StoredOperator.clearedAction formalV
        (ChannelNetwork811.channelSource formalV) n = 0) := by
  exact forall_congr' braid_action_eq_zero_iff

#print axioms formalV_ne_zero
#print axioms source_sequence
#print axioms clearing_ne_zero
#print axioms braid_action_normalization
#print axioms braid_action_eq_zero_iff
#print axioms braid_ann_all_iff
end
end JonesRec.Ore.Check.Ann.A811StoredBraidAction
