import JonesRec.Skein.K811Color2MovingPoleSecondTransport811

/-! Finite second-axis primitive on the actual forty-four-state source.
Both endpoints are retained; the terminal row is already canceled. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondFinite811
open Holonomic ThirdEndpointSource811 K811Color2MovingPoleSecondTransport811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

def moment44 (v N Y Z : K) : Fin 11 × Fin 4 → K :=
  raised44 v N Y Z - flux44 v N Y

/-- Full finite primitive, including color zero. The interior transport comes
from the actual source law; no vanishing or annihilation premise is used. -/
theorem actual_finite_relation (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    (∑ k ∈ Finset.range (n+1),
      dotProduct (moment44 v (v^n) ((v^k)^2) ((v^k3)^2)) (source44 v n k k3)) =
    dotProduct (raised44 v (v^n) ((v^n)^2) ((v^k3)^2)) (source44 v n n k3) -
      dotProduct (flux44 v (v^n) 1) (source44 v n 0 k3) := by
  have hs := SelectedMomentAssembly.contracted_terminal (0 : K →+ K)
    (fun _ => 0)
    (fun k => dotProduct (moment44 v (v^n) ((v^k)^2) ((v^k3)^2)) (source44 v n k k3))
    (fun k => dotProduct (flux44 v (v^n) ((v^k)^2)) (source44 v n k k3))
    (dotProduct (raised44 v (v^n) ((v^n)^2) ((v^k3)^2)) (source44 v n n k3)) n
    (fun k hk => by simpa [moment44] using actual_interior_flux v n k k3 hk)
    (by simp [moment44,sub_dotProduct])
  simpa using hs

open K811Color2MovingPoleBornPartialFractions811
open K811Color2MovingPoleBornFutureFlux811

def remaining44 (v N Y Z : K) (it : Fin 11 × Fin 4) : K :=
  constantRow v N it.1 + mixedRow v N it.1 / (Y-mixedPoint v N) +
    futureRow v N it.1 / (futurePoint v N-normalizationPoint v N) +
    raised44 v N Y Z it

theorem actual_row_decomposition (v : K) [Ore.QGeneric v] (n k k3 : ℕ)
    (hk : k≤n) :
    (fun it : Fin 11 × Fin 4 =>
      K811Color2MovingPoleBornRows811.retainedRow v (v^n) (v^k) it.1) =
    remaining44 v (v^n) ((v^k)^2) ((v^k3)^2) -
      moment44 v (v^n) ((v^k)^2) ((v^k3)^2) := by
  funext it
  rw [actual_row v n k hk it.1]
  simp only [remaining44,moment44,Pi.sub_apply,flux44,flux]
  ring

/-- The physical old-box sum after the concrete future-pole primitive.
The remaining row and both boundary contractions are explicit. -/
theorem actual_old_sum (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    (∑ k ∈ Finset.range (n+1), K811Color2MovingPoleBox811.oldReadout v n k k3) =
    K811Color2MovingPoleSecondRow811.thirdScale v (v^n) ((v^k3)^2) *
      ((∑ k ∈ Finset.range (n+1),
        dotProduct (remaining44 v (v^n) ((v^k)^2) ((v^k3)^2)) (source44 v n k k3)) +
        dotProduct (flux44 v (v^n) 1) (source44 v n 0 k3) -
        dotProduct (raised44 v (v^n) ((v^n)^2) ((v^k3)^2)) (source44 v n n k3)) := by
  have hrow (k : ℕ) (hk : k∈Finset.range (n+1)) :
      K811Color2MovingPoleBox811.oldReadout v n k k3 =
      K811Color2MovingPoleSecondRow811.thirdScale v (v^n) ((v^k3)^2) *
        (dotProduct (remaining44 v (v^n) ((v^k)^2) ((v^k3)^2)) (source44 v n k k3) -
         dotProduct (moment44 v (v^n) ((v^k)^2) ((v^k3)^2)) (source44 v n k k3)) := by
    have hkn : k≤n := by have := Finset.mem_range.mp hk; omega
    rw [K811Color2MovingPoleSecondRow811.actual_old_readout v n k k3 hkn]
    have hd := congrArg (fun row => dotProduct row (source44 v n k k3))
      (actual_row_decomposition v n k k3 hkn)
    rw [sub_dotProduct] at hd
    rw [← hd]
    simp only [dotProduct,Fintype.sum_prod_type,Finset.mul_sum]
  rw [Finset.sum_congr rfl hrow,← Finset.mul_sum,Finset.sum_sub_distrib,
    actual_finite_relation v n k3]
  ring

#print axioms actual_old_sum
#print axioms actual_finite_relation
end
end JonesRec.Skein.K811Color2MovingPoleSecondFinite811
