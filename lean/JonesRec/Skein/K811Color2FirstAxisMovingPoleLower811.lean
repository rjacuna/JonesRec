import JonesRec.Skein.K811Color2FirstAxisMovingPoleReadout811
import JonesRec.Holonomic.RankFourPrimitiveBinding811

/-! The genuine lower first-index flux in the original solver gauge.
Both positive basis entries and both negative incident entries are retained.
This binds a required boundary of the accepted strict moving-pole readout;
it neither asserts that boundary zero nor supplies the complete W2 identity. -/
namespace JonesRec.Skein.K811Color2FirstAxisMovingPoleLower811
open K811Color2FirstAxisOriginalVector811 K811Color2FirstAxisVectorTransport811
open Holonomic Holonomic.RankFourPrimitiveBinding811
open Holonomic.Boundary13State811 (tailBits)
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

/-- Literal original flux contracted with the already proved lower embedding.
Only coefficient data occur here; there is no vanishing assertion. -/
def lowerCoefficient (v N V2 : K) (a : Fin 2) : K :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    originalFlux v N 1 (V2^2) i j *
      (LowerFaceState811.positiveMatrix v N * basisChange v) i a *
      (![1,LowerFaceState811.negativeRatio v N V2] : Fin 2 → K) j

/-- The actual old lower endpoint is the original eight-state lower source,
not a scalar seed and not a suppressed endpoint. -/
theorem actual_original_lower_state (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2 ≤ n) (a b : Fin 2) :
    originalFluxState v n 0 k2 k3 a b =
      ∑ r : Fin 2, lowerCoefficient v (v^n) (v^k2) r *
        solverReduced v n k2 k3 (r,(a,b)) := by
  have hp := LowerFaceState811.positive_state v n
  rw [basis_change v Ore.QGeneric.ne_zero n,Matrix.mulVec_mulVec] at hp
  have hn := LowerFaceState811.negative_state v n k2 h2
  simp only [originalFluxState,fluxState,pow_zero,one_pow,
    WeightedChannelState811.state,ChannelState811.tensor,
    ChannelTensorState.tensorState,ChannelState811.vertices,
    FirstAxisSourceRow811.coord,Fin.prod_univ_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.prod_univ_zero,mul_one]
  rw [hp,hn]
  simp only [lowerCoefficient,solverReduced,LowerFaceState811.tail,
    Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

/-- Substitute the independently proved lower endpoint into its actual
strict finite-sum consumer. The genuine old upper endpoint remains explicit. -/
theorem actual_strict_readout_with_lower_source (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    (∑ k ∈ Finset.range n,
      (TwistedSource811.scale v (n+1) * ChannelNetwork811.term v (n+1) k k2 k3) /
        ((v^k)^2-1/(v^6*(v^n)^2))) =
    FirstAxisColorOne811.remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
      ∑ t : Fin 4,
        (originalFluxState v n n k2 k3 (tailBits t).1 (tailBits t).2 -
          (∑ r : Fin 2, lowerCoefficient v (v^n) (v^k2) r *
            solverReduced v n k2 k3 (r,tailBits t)) +
          ∑ i : Fin 13,
            K811Color2FirstAxisMovingPoleProducts811.savedCoefficient v (v^n) ((v^k2)^2) i *
              (∑ k ∈ Finset.range n, Boundary13State811.state v n k k2 k3 (i,t))) := by
  rw [K811Color2FirstAxisMovingPoleReadout811.actual_strict_moving_pole_readout
    v n k2 k3 h2 h3]
  simp_rw [actual_original_lower_state v n k2 k3 h2]

#print axioms actual_original_lower_state
#print axioms actual_strict_readout_with_lower_source
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleLower811
