import JonesRec.Skein.K811Color2MovingPoleBornFutureReduction811

/-! The future-reduced physical born face, with both endpoints bound into
source1319 and the remaining rational moment row exposed. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornReducedReadout811
open Holonomic K811Color2MovingPoleBornFutureReduction811
open K811Color2MovingPoleBornFutureFlux811 K811Color2MovingPoleBornPartialFractions811
open K811Color2MovingPoleBornCanceledMatrix811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

def core (v N Y : K) : Matrix (Fin 11) (Fin 11) K :=
  fun r j => ![reduced v N Y 0 j,
    direct v N Y 0 j,direct v N Y 1 j,direct v N Y 2 j,
    reduced v N Y 1 j,
    direct v N Y 3 j,direct v N Y 4 j,direct v N Y 5 j,
    direct v N Y 6 j,direct v N Y 7 j,
    if j=10 then childScalar v N Y else 0] r

def simplifiedRaised (v N Y : K) : Fin 11 → K :=
  raisedFactor v N Y • (futureRow v N ᵥ* core v N Y)

theorem actual_raised_simplified (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    raised v (v^n) ((v^k)^2) = simplifiedRaised v (v^n) ((v^k)^2) := by
  ext j
  change (∑ i : Fin 11, dividedShift v (v^n) ((v^k)^2) i *
      (core v (v^n) ((v^k)^2) i j * Born3SecondBinding811.nodeD v (v^n) ((v^k)^2))) =
    raisedFactor v (v^n) ((v^k)^2) *
      ∑ i : Fin 11, futureRow v (v^n) i * core v (v^n) ((v^k)^2) i j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (dividedShift v (v^n) ((v^k)^2) i *
        Born3SecondBinding811.nodeD v (v^n) ((v^k)^2)) *
        core v (v^n) ((v^k)^2) i j := by ring
    _ = _ := by rw [actual_divided_node v n k hk i]; ring

def simplifiedRemaining (v N Y : K) (j : Fin 11) : K :=
  simplifiedRaised v N Y j + futureRow v N j/(futurePoint v N-normalizationPoint v N)

theorem actual_remaining (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    remaining v (v^n) ((v^k)^2) = simplifiedRemaining v (v^n) ((v^k)^2) := by
  funext j
  unfold remaining simplifiedRemaining
  rw [actual_raised_simplified v n k hk]

open ActualMomentSource811

def endpointRow1319 (n : ℕ) : Fin 1319 → Scalar :=
  Fin.append (0 : Fin 1068 → Scalar)
    (Fin.append (0 : Fin 174 → Scalar)
      (Fin.append (0 : Fin 55 → Scalar)
        (Fin.append (flux v (v^n) 1) (-simplifiedRaised v (v^n) ((v^n)^2)))))

theorem actual_endpoint_source (frame future : Profile) (n : ℕ) :
    dotProduct (endpointRow1319 n) (source1319 frame future n) =
    dotProduct (flux v (v^n) 1) (ThirdEndpointSource811.born3Source v n 0) -
    dotProduct (raised v (v^n) ((v^n)^2)) (ThirdEndpointSource811.born3Source v n n) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  unfold endpointRow1319 source1319
  rw [PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct]
  simp only [zero_dotProduct,zero_add,neg_dotProduct]
  rw [actual_raised_simplified v n n (by omega)]
  ring

theorem actual_future_readout (frame future : Profile) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), dotProduct
      (fun j => futureRow v (v^n) j/(futurePoint v (v^n)-(v^k)^2))
      (ThirdEndpointSource811.born3Source v n k)) =
    (∑ k ∈ Finset.range (n+1), dotProduct (simplifiedRemaining v (v^n) ((v^k)^2))
      (ThirdEndpointSource811.born3Source v n k)) +
    dotProduct (endpointRow1319 n) (source1319 frame future n) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  rw [actual_future_reduction,actual_endpoint_source]
  have hs : (∑ k ∈ Finset.range (n+1), dotProduct (remaining v (v^n) ((v^k)^2))
      (ThirdEndpointSource811.born3Source v n k)) =
      ∑ k ∈ Finset.range (n+1), dotProduct (simplifiedRemaining v (v^n) ((v^k)^2))
        (ThirdEndpointSource811.born3Source v n k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [actual_remaining v n k (by have h := Finset.mem_range.mp hk; omega)]
  rw [hs]
  ring

#print axioms actual_raised_simplified
#print axioms actual_endpoint_source
#print axioms actual_future_readout
end
end JonesRec.Skein.K811Color2MovingPoleBornReducedReadout811
