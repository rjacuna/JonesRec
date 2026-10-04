import JonesRec.Skein.K811Color2MovingPoleEndpointCoefficients811.C0
import JonesRec.Skein.K811Color2MovingPoleEndpointCoefficients811.C1
import JonesRec.Skein.K811Color2MovingPoleEndpointCoefficients811.C2
import JonesRec.Skein.K811Color2MovingPoleEndpointCoefficients811.C3
import JonesRec.Skein.K811Color2FirstAxisMovingPoleFiniteSource811

/-! Contract the regularized endpoint coefficients with actual channel states.
The resulting complete-box balance consumes the proved singular face and
retains the actual lower source. -/
namespace JonesRec.Skein.K811Color2MovingPoleEndpointState811
open Holonomic K811Color2MovingPoleEndpointCoefficients811
open K811Color2FirstAxisMovingPoleProducts811
open K811Color2FirstAxisMovingPoleRegularized811
open K811Color2FirstAxisSavedBasis811 K811Color2FirstAxisOriginalVector811
open K811Color2FirstAxisVectorTransport811 K811Color2FirstAxisMovingPoleFace811
open K811Color2FirstAxisMovingPoleFiniteSource811 K811Color2FirstAxisMovingPoleLower811
open K811Color2FirstAxisMovingPoleStateBalance811
open Holonomic.Boundary13State811 (tailBits)
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem actual_endpoint_coefficient (v : K) [Ore.QGeneric v]
    (n k2 : ℕ) (h2 : k2≤n) (c : Fin 4) :
    K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^n)^2) ((v^k2)^2) =
      -(∑ j : Fin 4, dividedFlux v (v^n) ((v^n)^2) ((v^k2)^2) j *
        endpointIncident v (v^n) (v^k2) j c) -
      originalFlux v (v^n) ((v^n)^2) ((v^k2)^2) (tailBits c).1 (tailBits c).2 +
      ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
        savedBasis v (v^n) ((v^n)^2) ((v^k2)^2) i c := by
  have hF := K811Color2FirstAxisNormalizedEndpoint811.actual_regular_factors v n n k2 h2
  have hq : v^2-1 ≠ 0 := QSeries.RacahNewton.power_minus_ne v 2 (by omega)
  fin_cases c
  · exact coefficient0 v (v^n) (v^k2) hF hq
  · exact coefficient1 v (v^n) (v^k2) hF hq
  · exact coefficient2 v (v^n) (v^k2) hF hq
  · exact coefficient3 v (v^n) (v^k2) hF hq

private theorem row_dot (a b : Fin 2) (f : Fin 4 → K) (s : (Fin 4 → Fin 2) → K) :
    dotProduct (row a b f) s = ∑ j : Fin 4,
      f j * s (FirstAxisSourceRow811.coord (tailBits j).1 (tailBits j).2 a b) := by
  classical
  simp [row,Fin.sum_univ_succ,add_dotProduct,single_dotProduct]
  ring

private theorem row_matrix_dot (A B : Matrix (Fin 2) (Fin 2) K)
    (s : (Fin 4 → Fin 2) → K) (a b : Fin 2) (f : Fin 4 → K) :
    dotProduct ((row a b f) ᵥ* ChannelTensorState.tensorMatrix ![A,B,1,1]) s =
      ∑ c : Fin 4, (∑ j : Fin 4,
        f j * (A (tailBits j).1 (tailBits c).1 * B (tailBits j).2 (tailBits c).2)) *
          s (FirstAxisSourceRow811.coord (tailBits c).1 (tailBits c).2 a b) := by
  rw [← Matrix.dotProduct_mulVec,row_dot]
  simp only [tensor_action,Fin.sum_univ_succ,tailBits,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val]
  ring

/-- The regularized coefficient contraction is the proved actual endpoint flux law. -/
theorem actual_endpoint_flux_contraction (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (t : Fin 4) :
    (∑ c : Fin 4,
      (-(∑ j : Fin 4, dividedFlux v (v^n) ((v^n)^2) ((v^k2)^2) j *
        endpointIncident v (v^n) (v^k2) j c) -
        originalFlux v (v^n) ((v^n)^2) ((v^k2)^2) (tailBits c).1 (tailBits c).2) *
      firstState v n n k2 k3 t c) =
    dotProduct (differenceRow v n n k2 k3 (tailBits t).1 (tailBits t).2)
      (WeightedChannelState811.state v n n k2 k3) := by
  unfold differenceRow
  rw [sub_dotProduct,Matrix.neg_vecMul,neg_dotProduct,original_row_dot]
  simp only [dividedRow,ChannelState811.matricesK1,
    ChannelLocalRational811.leafK_at,ChannelLocalRational811.nodeK_at,row_matrix_dot]
  simp only [endpointIncident,firstState,originalFluxState,fluxState,
    Fin.sum_univ_succ,tailBits,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val]
  ring

theorem actual_endpoint_state_balance (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2≤n) (t : Fin 4) :
    K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^n)^2) ((v^k2)^2) *
      (∑ c : Fin 4, firstState v n n k2 k3 t c) =
    dotProduct (differenceRow v n n k2 k3 (tailBits t).1 (tailBits t).2)
      (WeightedChannelState811.state v n n k2 k3) +
    ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
      Boundary13State811.state v n n k2 k3 (i,t) := by
  calc
    _ = ∑ c : Fin 4,
        ((-(∑ j : Fin 4, dividedFlux v (v^n) ((v^n)^2) ((v^k2)^2) j *
          endpointIncident v (v^n) (v^k2) j c) -
          originalFlux v (v^n) ((v^n)^2) ((v^k2)^2) (tailBits c).1 (tailBits c).2) +
          ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
            savedBasis v (v^n) ((v^n)^2) ((v^k2)^2) i c) *
        firstState v n n k2 k3 t c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [actual_endpoint_coefficient v n k2 h2 c]
    _ = (∑ c : Fin 4,
        (-(∑ j : Fin 4, dividedFlux v (v^n) ((v^n)^2) ((v^k2)^2) j *
          endpointIncident v (v^n) (v^k2) j c) -
          originalFlux v (v^n) ((v^n)^2) ((v^k2)^2) (tailBits c).1 (tailBits c).2) *
        firstState v n n k2 k3 t c) +
        ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
          (∑ c : Fin 4, savedBasis v (v^n) ((v^n)^2) ((v^k2)^2) i c *
            firstState v n n k2 k3 t c) := by
      simp only [add_mul,Finset.sum_add_distrib]
      congr 1
      simp only [Finset.sum_mul,mul_assoc,Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      rw [actual_endpoint_flux_contraction]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simpa only [firstState] using congrArg
        (fun z : K => savedCoefficient v (v^n) ((v^k2)^2) i * z)
        (actual_saved_basis_state v n n k2 k3 i t)

/-- Complete old-box state balance, including the singular first endpoint. -/
theorem actual_state_balance_le (v : K) [Ore.QGeneric v]
    (n k1 k2 k3 : ℕ) (h1 : k1≤n) (h2 : k2≤n) (t : Fin 4) :
    K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^k1)^2) ((v^k2)^2) *
      (∑ c : Fin 4, firstState v n k1 k2 k3 t c) =
    dotProduct (differenceRow v n k1 k2 k3 (tailBits t).1 (tailBits t).2)
      (WeightedChannelState811.state v n k1 k2 k3) +
    ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
      Boundary13State811.state v n k1 k2 k3 (i,t) := by
  by_cases hi : k1<n
  · rw [← actual_cleared_flux_point v n k1 k2 k3 h1]
    exact actual_state_balance v n k1 k2 k3 hi h2 t
  · have he : k1=n := by omega
    subst k1
    exact actual_endpoint_state_balance v n k2 k3 h2 t

/-- The original thirteen retained moments over the full old box, with the
actual lower source supplied by the accepted complete flux telescope. -/
theorem actual_finite_balance (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2≤n) (t : Fin 4) :
    (∑ k ∈ Finset.range (n+1),
      K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^k)^2) ((v^k2)^2) *
        (∑ c : Fin 4, firstState v n k k2 k3 t c)) =
    -(∑ r : Fin 2, lowerCoefficient v (v^n) (v^k2) r *
      RankFourPrimitiveBinding811.solverReduced v n k2 k3 (r,tailBits t)) +
    ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
      (∑ k ∈ Finset.range (n+1), Boundary13State811.state v n k k2 k3 (i,t)) := by
  calc
    _ = ∑ k ∈ Finset.range (n+1),
        (dotProduct (differenceRow v n k k2 k3 (tailBits t).1 (tailBits t).2)
          (WeightedChannelState811.state v n k k2 k3) +
          ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
            Boundary13State811.state v n k k2 k3 (i,t)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact actual_state_balance_le v n k k2 k3
        (by have h := Finset.mem_range.mp hk; omega) h2 t
    _ = _ := by
      rw [Finset.sum_add_distrib,actual_cleared_flux_finite v n k2 k3 h2]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

#print axioms actual_endpoint_coefficient
#print axioms actual_endpoint_flux_contraction
#print axioms actual_endpoint_state_balance
#print axioms actual_state_balance_le
#print axioms actual_finite_balance
end
end JonesRec.Skein.K811Color2MovingPoleEndpointState811
