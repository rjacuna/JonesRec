import JonesRec.Skein.K811Color2FirstAxisState811

namespace JonesRec.Skein.K811Color2FirstAxisFinite811
open K811Color2FirstAxisMovingPole811 K811Color2FirstAxisState811
open Holonomic.ChannelState811Rational Holonomic.FirstAxisSourceRow811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def sourceTerm (v : K) (n k1 k2 k3 : ℕ) (a b : Fin 2) : K :=
  (colorEdge v (v^n) ((v^k1)^2) / ((v^k1)^2-1/(v^6*(v^n)^2))) *
    Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 a b)
def fluxState (v : K) (n k1 k2 k3 : ℕ) (a b : Fin 2) : K :=
  flux v (v^n) ((v^k1)^2) ((v^k2)^2) *
    Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 a b)
def remainderTerm (v : K) (n k1 k2 k3 : ℕ) (a b : Fin 2) : K :=
  (constant v (v^n) ((v^k2)^2) +
    pole_coefficient v (v^n) ((v^k2)^2) / ((v^k1)^2-1/(v^4*(v^n)^2))) *
      Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 a b)
def defectTerm (v : K) (n k1 k2 k3 : ℕ) (a b : Fin 2) : K :=
  flux v (v^n) (v^2*(v^k1)^2) ((v^k2)^2) *
    (coefficient v (v^n) (v^k1) (v^k2) 0 1 *
        Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 0 1 a b) +
      coefficient v (v^n) (v^k1) (v^k2) 1 0 *
        Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 1 0 a b) +
      coefficient v (v^n) (v^k1) (v^k2) 1 1 *
        Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 1 1 a b))

/-- Actual finite old strict-box telescope. Both flux boundaries and all higher
source coordinates remain present. The old endpoint k1=n and new color faces
n+1,n+2 are separate obligations, not covered by this statement. -/
theorem actual_strict_box (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2≤n) (a b : Fin 2) :
    (∑ k1 ∈ Finset.range n, sourceTerm v n k1 k2 k3 a b) =
    fluxState v n n k2 k3 a b - fluxState v n 0 k2 k3 a b +
      (∑ k1 ∈ Finset.range n, remainderTerm v n k1 k2 k3 a b) -
      (∑ k1 ∈ Finset.range n, defectTerm v n k1 k2 k3 a b) := by
  have hp (k1 : ℕ) (h1 : k1<n) : sourceTerm v n k1 k2 k3 a b =
      fluxState v n (k1+1) k2 k3 a b - fluxState v n k1 k2 k3 a b +
      remainderTerm v n k1 k2 k3 a b - defectTerm v n k1 k2 k3 a b := by
    have he : (v^(k1+1))^2 = v^2*(v^k1)^2 := by
      rw [show v^(k1+1)=v*v^k1 from pow_succ' v k1]
      ring
    simp only [sourceTerm,fluxState,remainderTerm,defectTerm,he]
    exact actual_moving_pole_state v n k1 k2 k3 h1 h2 a b
  calc
    _ = ∑ k1 ∈ Finset.range n,
        (fluxState v n (k1+1) k2 k3 a b - fluxState v n k1 k2 k3 a b +
          remainderTerm v n k1 k2 k3 a b - defectTerm v n k1 k2 k3 a b) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hp k (Finset.mem_range.mp hk)
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_range_sub (fun k => fluxState v n k k2 k3 a b) n]

#print axioms actual_strict_box
end
end JonesRec.Skein.K811Color2FirstAxisFinite811
