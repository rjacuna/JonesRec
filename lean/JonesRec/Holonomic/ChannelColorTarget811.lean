import JonesRec.Holonomic.ChannelFlux811

/-! Pullback of color-shifted actual source terms to the full sixteen-state row.
The initial box bounds are explicit: new support appearing at a higher color
must be treated separately during finite-sum assembly. No annihilation or
recurrence for a residual is assumed. -/
namespace JonesRec.Holonomic.ChannelColorTarget811
open scoped Matrix
variable {K : Type*} [Field K]
abbrev Coordinate := WeightedChannelRational811.Coordinate
noncomputable section

/-- Ordered color transports; the later matrix acts on the left. -/
def transport (v N V1 V2 V3 : K) : ℕ → Matrix Coordinate Coordinate K
  | 0 => 1
  | r+1 => WeightedChannelRational811.matrixN v (v^r*N) V1 V2 V3 *
      transport v N V1 V2 V3 r

theorem transport_state (v : K) [Ore.QGeneric v] (n k1 k2 k3 r : ℕ)
    (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    WeightedChannelState811.state v (n+r) k1 k2 k3 =
      (transport v (v^n) (v^k1) (v^k2) (v^k3) r).mulVec
        (WeightedChannelState811.state v n k1 k2 k3) := by
  induction r with
  | zero => simp [transport]
  | succ r ih =>
    have hn : v^(n+r) = v^r*v^n := by rw [pow_add, mul_comm]
    rw [Nat.add_succ, WeightedChannelRational811.state_n v (n+r) k1 k2 k3
      (by omega) (by omega) (by omega), hn, ih, Matrix.mulVec_mulVec]
    rfl

/-- The readout row of an iterated full color transport. -/
def colorRow (v N V1 V2 V3 : K) (r : ℕ) : Coordinate → K :=
  transport v N V1 V2 V3 r (fun _ => 0)

theorem shifted_term (v : K) [Ore.QGeneric v] (n k1 k2 k3 r : ℕ)
    (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    TwistedSource811.scale v (n+r)*ChannelNetwork811.term v (n+r) k1 k2 k3 =
      dotProduct (colorRow v (v^n) (v^k1) (v^k2) (v^k3) r)
        (WeightedChannelState811.state v n k1 k2 k3) := by
  rw [← WeightedChannelState811.readout, transport_state v n k1 k2 k3 r h1 h2 h3]
  rfl

/-- Color coefficients are arbitrary; the producer's exact Ahat supplies them. -/
def targetRow (v N V1 V2 V3 : K) (order : ℕ) (a : Fin (order+1) → K) :
    Coordinate → K := ∑ r, a r • colorRow v N V1 V2 V3 r.val

theorem target_terms (v : K) [Ore.QGeneric v] (n k1 k2 k3 order : ℕ)
    (a : Fin (order+1) → K) (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    (∑ r : Fin (order+1), a r * (TwistedSource811.scale v (n+r.val)*
      ChannelNetwork811.term v (n+r.val) k1 k2 k3)) =
      dotProduct (targetRow v (v^n) (v^k1) (v^k2) (v^k3) order a)
        (WeightedChannelState811.state v n k1 k2 k3) := by
  simp only [targetRow, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [shifted_term v n k1 k2 k3 r.val h1 h2 h3]

end
#print axioms transport_state
#print axioms shifted_term
#print axioms target_terms
end JonesRec.Holonomic.ChannelColorTarget811
