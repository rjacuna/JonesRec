import JonesRec.Holonomic.PhysicalSecondPrimitiveTop811

/-! The exact nonzero gauge of the canonical regularized second primitive
top, in the squared source variables. No singular interior matrix is used. -/
namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopRational811
open QSeries QSeries.RacahNewton ThirdEndpointTail811 ThirdEndpointRational811
open PhysicalSecondPrimitiveTop811 LowerSymmetryFutureSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def rationalTopFactor (v N : K) : K :=
  N^2*(v^2-1)^2*(1+v^2*N^2)/(v^2*N^2-1)

theorem top_factor_outside (v : K) [Ore.QGeneric v] (n : ℕ) :
    topFactor v n=regularizedGauge v n (n+1)/outsideRatio v n := by
  have h1 : qn v ((n : ℤ)+1)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quantum_generic v (n+1) (n+1) (by omega) le_rfl
  have h2 : qn v (2*(n : ℤ)+2)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      quantum_generic v (2*n+2) (2*n+2) (by omega) le_rfl
  unfold topFactor outsideRatio
  field_simp [h1,h2]

theorem actual_rational_top_factor (v : K) [Ore.QGeneric v] (n : ℕ) :
    topFactor v n=rationalTopFactor v (v^n) := by
  rw [top_factor_outside,future_gauge_binding,outside_at]
  have h := ThirdEndpointRational811.regular_at v n 0
  unfold ThirdEndpointRational811.outside rationalTopFactor
  rw [(original_factorization v (v^n) 1).2]
  have hn : outsideNumerator v (v^n) = -v*(v^2*(v^n)^2-1) := by
    unfold outsideNumerator
    ring
  rw [hn]
  field_simp [h.v_ne,h.N_ne,h.color,h.quantum,h.color_plus]
  ring

def survivingColumn : Fin 12 → Fin 44 := ![10,11,14,15,30,31,34,35,38,39,42,43]

theorem actual_mask_columns (c : Fin 44) :
    active ((finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).symm c) ↔
      c=10 ∨ c=11 ∨ c=14 ∨ c=15 ∨ c=30 ∨ c=31 ∨ c=34 ∨ c=35 ∨ c=38 ∨ c=39 ∨ c=42 ∨ c=43 := by
  fin_cases c <;>
    simp [active,volumeActive,ThirdEndpointSource811.originalIncident,
      Boundary13State811.incident,Boundary13State811.tailBits,finProdFinEquiv]
  all_goals decide

theorem actual_terminal_contraction (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (h3 : k3≤n) (a : Fin 44 → K) :
    dotProduct a (regularizedSource44 v n (n+1) k3)=
      rationalTopFactor v (v^n)*dotProduct (fun j : Fin 12 => ∑ c : Fin 44,
        maskedRow a c*TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2) c j)
        (ThirdCoupledSource811.actualTerminalFamily12 v n k3) := by
  rw [PhysicalSecondPrimitiveTop811.actual_terminal_contraction v hv n k3 h3,
    actual_rational_top_factor]

#print axioms top_factor_outside
#print axioms actual_rational_top_factor
#print axioms actual_mask_columns
#print axioms actual_terminal_contraction
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopRational811
