import JonesRec.Skein.K811Color2FirstAxisMovingPoleStateBalance811
import JonesRec.Skein.K811Color2MovingPoleColorReadout811
import Mathlib.Data.Fintype.BigOperators

/-! Assemble the actual first-color moving-pole contribution over the strict
old first-index box. The outside color factor and all sixteen source entries
are retained. This is one contribution to W2, not the complete W2 readout. -/
namespace JonesRec.Skein.K811Color2FirstAxisMovingPoleReadout811
open K811Color2FirstAxisMovingPoleStateBalance811
open K811Color2FirstAxisMovingPoleProducts811
open K811Color2FirstAxisOriginalVector811
open Holonomic.Boundary13State811 (tailBits)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

private def pairIndex (a b : Fin 2) : Fin 4 :=
  ⟨2*a.val+b.val, by omega⟩

/-- Reindex the sixteen actual coordinates into two four-entry pairs. -/
private def pairedCoordinates : Fin 4 × Fin 4 ≃ (Fin 4 → Fin 2) where
  toFun p := Holonomic.FirstAxisSourceRow811.coord
    (tailBits p.1).1 (tailBits p.1).2 (tailBits p.2).1 (tailBits p.2).2
  invFun d := (pairIndex (d 0) (d 1),pairIndex (d 2) (d 3))
  left_inv p := by
    rcases p with ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> rfl
  right_inv d := by
    change Holonomic.FirstAxisSourceRow811.coord
      (tailBits (pairIndex (d 0) (d 1))).1 (tailBits (pairIndex (d 0) (d 1))).2
      (tailBits (pairIndex (d 2) (d 3))).1 (tailBits (pairIndex (d 2) (d 3))).2 = d
    ext i
    fin_cases i
    · generalize d 0 = a, d 1 = b
      fin_cases a <;> fin_cases b <;> rfl
    · generalize d 0 = a, d 1 = b
      fin_cases a <;> fin_cases b <;> rfl
    · generalize d 2 = a, d 3 = b
      fin_cases a <;> fin_cases b <;> rfl
    · generalize d 2 = a, d 3 = b
      fin_cases a <;> fin_cases b <;> rfl

private theorem sum_coordinates (s : (Fin 4 → Fin 2) → K) :
    (∑ d, s d) = ∑ t : Fin 4, ∑ c : Fin 4,
      s (Holonomic.FirstAxisSourceRow811.coord
        (tailBits c).1 (tailBits c).2 (tailBits t).1 (tailBits t).2) := by
  rw [← pairedCoordinates.sum_comp s,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem actual_sum_first_states (v : K) (n k1 k2 k3 : ℕ) :
    (∑ d : Fin 4 → Fin 2, Holonomic.WeightedChannelState811.state v n k1 k2 k3 d) =
    ∑ t : Fin 4, ∑ c : Fin 4, firstState v n k1 k2 k3 t c :=
  sum_coordinates _

/-- The actual incoming first-color contribution now has its complete strict
first-axis reduction, with literal Boundary13 coefficients and genuine old
upper/lower fluxes. No coefficient or source relation is assumed. -/
theorem actual_strict_moving_pole_readout (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2≤n) (h3 : k3≤n) :
    (∑ k ∈ Finset.range n,
      (Holonomic.TwistedSource811.scale v (n+1) *
        Holonomic.ChannelNetwork811.term v (n+1) k k2 k3) /
        ((v^k)^2-1/(v^6*(v^n)^2))) =
    Holonomic.FirstAxisColorOne811.remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
      ∑ t : Fin 4,
        (originalFluxState v n n k2 k3 (tailBits t).1 (tailBits t).2 -
          originalFluxState v n 0 k2 k3 (tailBits t).1 (tailBits t).2 +
          ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
            (∑ k ∈ Finset.range n,
              Holonomic.Boundary13State811.state v n k k2 k3 (i,t))) := by
  have hsplit (k : ℕ) :
      (∑ d : Fin 4 → Fin 2,
        K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^k)^2) ((v^k2)^2) *
          Holonomic.WeightedChannelState811.state v n k k2 k3 d) =
      ∑ t : Fin 4,
        K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^k)^2) ((v^k2)^2) *
          (∑ c : Fin 4, firstState v n k k2 k3 t c) := by
    rw [← Finset.mul_sum,actual_sum_first_states,Finset.mul_sum]
  calc
    _ = ∑ k ∈ Finset.range n,
        Holonomic.FirstAxisColorOne811.remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
          ∑ t : Fin 4,
            K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^k)^2) ((v^k2)^2) *
              (∑ c : Fin 4, firstState v n k k2 k3 t c) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [K811Color2MovingPoleColorReadout811.actual_first_color_moving_pole
        v n k k2 k3 (Finset.mem_range.mp hk) h2 h3,hsplit]
    _ = Holonomic.FirstAxisColorOne811.remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
        ∑ t : Fin 4, ∑ k ∈ Finset.range n,
          K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^k)^2) ((v^k2)^2) *
            (∑ c : Fin 4, firstState v n k k2 k3 t c) := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      exact actual_strict_finite_balance v n k2 k3 h2 t

#print axioms actual_sum_first_states
#print axioms actual_strict_moving_pole_readout
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleReadout811
