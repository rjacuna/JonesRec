import JonesRec.Skein.K811Color2MovingPoleSecondTail811

/-! Physical next-color readout after the complete finite second-axis primitive.
The remaining rational row is split into its two actual tail classes. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondReadout811
open Holonomic ThirdEndpointSource811
open K811Color2MovingPoleSecondTransport811 K811Color2MovingPoleSecondTail811
open K811Color2MovingPoleSecondFinite811 K811Color2MovingPoleSecondRow811
open K811Color2MovingPoleBornPartialFractions811 K811Color2MovingPoleBornFutureFlux811
open K811Color2MovingPoleBornReducedReadout811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

def reducedRaised44 (v N Y Z : K) (it : Fin 11 × Fin 4) : K :=
  if it.2<2 then (dividedShift v N Y ᵥ* core v N Y) it.1 * headFactor v N Y Z
  else reducedCrossFactor v N Y Z * (futureRow v N ᵥ* core v N Y) it.1 +
    simplifiedRaised v N Y it.1

def reducedRemaining44 (v N Y Z : K) (it : Fin 11 × Fin 4) : K :=
  constantRow v N it.1 + mixedRow v N it.1/(Y-mixedPoint v N) +
    futureRow v N it.1/(futurePoint v N-normalizationPoint v N) +
    reducedRaised44 v N Y Z it

theorem actual_reduced_raised (v : K) [Ore.QGeneric v] (n k k3 : ℕ) (hk : k≤n) :
    raised44 v (v^n) ((v^k)^2) ((v^k3)^2) =
      reducedRaised44 v (v^n) ((v^k)^2) ((v^k3)^2) := by
  funext it
  rw [actual_raised_split v n k k3 hk it.1 it.2]
  unfold reducedRaised44
  split_ifs
  · rfl
  · rw [actual_cross_row v n k k3 hk it.1]

theorem actual_reduced_remaining (v : K) [Ore.QGeneric v] (n k k3 : ℕ) (hk : k≤n) :
    remaining44 v (v^n) ((v^k)^2) ((v^k3)^2) =
      reducedRemaining44 v (v^n) ((v^k)^2) ((v^k3)^2) := by
  funext it
  unfold remaining44 reducedRemaining44
  rw [actual_reduced_raised v n k k3 hk]

def reducedBox (v : K) (n k3 : ℕ) : K :=
  thirdScale v (v^n) ((v^k3)^2) *
    ((∑ k ∈ Finset.range (n+1),
      dotProduct (reducedRemaining44 v (v^n) ((v^k)^2) ((v^k3)^2)) (source44 v n k k3)) +
      dotProduct (flux44 v (v^n) 1) (source44 v n 0 k3) -
      dotProduct (reducedRaised44 v (v^n) ((v^n)^2) ((v^k3)^2)) (source44 v n n k3))

theorem actual_reduced_box (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    (∑ k ∈ Finset.range (n+1), K811Color2MovingPoleBox811.oldReadout v n k k3) =
      reducedBox v n k3 := by
  rw [actual_old_sum]
  unfold reducedBox
  rw [actual_reduced_raised v n n k3 (le_refl n)]
  congr 3
  apply Finset.sum_congr rfl
  intro k hk
  rw [actual_reduced_remaining v n k k3 (by have := Finset.mem_range.mp hk; omega)]

/-- Unconditional physical next-color coordinate 2. The born face is fully
in source1319; the reduced box and second-created faces are still explicit. -/
theorem actual_next_readout (frame future : ActualMomentSource811.Profile) (n : ℕ) :
    (∑ k3 ∈ Finset.range (n+2),
      ThirdCoupledSource811.actualCoupled174 ActualMomentSource811.v (n+1) k3 2) =
    (∑ k3 ∈ Finset.range (n+1),
      (reducedBox ActualMomentSource811.v n k3 +
        K811Color2MovingPoleBox811.secondFace ActualMomentSource811.v n k3)) +
    (dotProduct (K811Color2MovingPoleBornFixedReadout811.completeRow1319 n)
      (ActualMomentSource811.source1319 frame future n) +
      K811Color2MovingPoleBox811.secondFace ActualMomentSource811.v n (n+1)) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  rw [K811Color2MovingPoleBornCompression811.actual_coupled_readout,
    K811Color2MovingPoleLowerCancellation811.actual_born_face frame future n]
  simp_rw [actual_reduced_box]

#print axioms actual_next_readout
#print axioms actual_reduced_box
end
end JonesRec.Skein.K811Color2MovingPoleSecondReadout811
