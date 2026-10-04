import JonesRec.Skein.K811Color2MovingPoleBornMatrixChart811

/-! Remaining future-reduced row in the original fifty-five born moments. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornFixedReadout811
open Holonomic K811Color2MovingPoleBornCubicChart811 K811Color2MovingPoleBornMatrixChart811
open K811Color2MovingPoleBornDirectChart811 K811Color2MovingPoleBornReducedReadout811
open K811Color2MovingPoleBornFutureReduction811 K811Color2MovingPoleBornPartialFractions811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

def remainingWeights (v N : K) (j : Fin 11) : Fin 5 → K :=
  (∑ i : Fin 11, futureRow v N i • matrixWeights v N i j) +
    Pi.single 0 (futureRow v N j/gap v N)

theorem remaining_chart (v N Y : K) (h : RankFourPrimitive811.Regular v N Y)
    (hc : v^6*N^4-1≠0) (ha : gap v N≠0) (j : Fin 11) :
    simplifiedRemaining v N Y j = dotProduct (remainingWeights v N j) (shapes v N Y) := by
  classical
  have hr : simplifiedRaised v N Y j =
      dotProduct (∑ i : Fin 11, futureRow v N i • matrixWeights v N i j) (shapes v N Y) := by
    change raisedFactor v N Y*(∑ i : Fin 11, futureRow v N i*core v N Y i j) = _
    rw [Finset.mul_sum,sum_dotProduct]
    simp only [smul_dotProduct,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← matrix_chart v N Y h hc ha i j]
    ring
  unfold simplifiedRemaining remainingWeights
  rw [add_dotProduct,single_dotProduct,hr]
  simp [shapes,gap]

open ActualMomentSource811

def remainingRow55 (n : ℕ) : Fin 55 → Scalar :=
  ∑ j : Fin 11, ∑ a : Fin 5,
    Pi.single (finProdFinEquiv (a,j)) (remainingWeights v (v^n) j a)

theorem actual_remaining_chart (n k : ℕ) (j : Fin 11) :
    simplifiedRemaining v (v^n) ((v^k)^2) j =
      dotProduct (remainingWeights v (v^n) j) (bornShape n k) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  have hc : v^6*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  exact remaining_chart v (v^n) ((v^k)^2)
    (RankFourPrimitive811.regular_lattice v n k) hc
    (K811Color2MovingPoleBornFutureFlux811.actual_normalization_guard v n) j

/-- The remaining rational row uses only the existing fifty-five moments. -/
theorem actual_remaining_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), dotProduct (simplifiedRemaining v (v^n) ((v^k)^2))
      (ThirdEndpointSource811.born3Source v n k)) =
      dotProduct (remainingRow55 n) (bornMoments55 n) := by
  classical
  simp only [remainingRow55,sum_dotProduct,single_dotProduct]
  unfold dotProduct
  simp_rw [actual_remaining_chart]
  unfold dotProduct bornMoments55
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

def remainingRow1319 (n : ℕ) : Fin 1319 → Scalar :=
  Fin.append (0 : Fin 1068 → Scalar)
    (Fin.append (0 : Fin 174 → Scalar)
      (Fin.append (remainingRow55 n) (Fin.append (0 : Fin 11 → Scalar) (0 : Fin 11 → Scalar))))

theorem actual_remaining_source (frame future : Profile) (n : ℕ) :
    dotProduct (remainingRow1319 n) (source1319 frame future n) =
      dotProduct (remainingRow55 n) (bornMoments55 n) := by
  unfold remainingRow1319 source1319
  rw [PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct]
  simp only [zero_dotProduct,zero_add,add_zero]

def completeRow1319 (n : ℕ) : Fin 1319 → Scalar :=
  K811Color2MovingPoleBornMomentAssembly811.fixedRow1319 n +
    remainingRow1319 n + endpointRow1319 n

private theorem future_sum_binding (n : ℕ) :
    dotProduct (futureRow v (v^n)) (K811Color2MovingPoleBornMomentAssembly811.futureMoments n) =
      ∑ k ∈ Finset.range (n+1), dotProduct
        (fun j => futureRow v (v^n) j/(futurePoint v (v^n)-(v^k)^2))
        (ThirdEndpointSource811.born3Source v n k) := by
  unfold dotProduct K811Color2MovingPoleBornMomentAssembly811.futureMoments
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Complete retained born-face reduction in the original fixed source.
Only the separate actual rank-four lower-source sum remains. -/
theorem actual_complete_born_face (frame future : Profile) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1),
      K811Color2MovingPoleBornCompression811.compressedBornReadout v n k) =
    dotProduct (completeRow1319 n) (source1319 frame future n) +
      ∑ k ∈ Finset.range (n+1),
        dotProduct (K811Color2MovingPoleBornRows811.lowerRow v (v^n) (v^k))
          (fun r => RankFourPrimitiveBinding811.solverReduced v n k n
            (r,Boundary13State811.tailBits 3)) := by
  rw [K811Color2MovingPoleBornMomentAssembly811.actual_born_face,
    future_sum_binding,actual_future_readout frame future n,actual_remaining_sum]
  simp only [completeRow1319,add_dotProduct,
    K811Color2MovingPoleBornMomentAssembly811.actual_fixed_source,actual_remaining_source]
  ring

#print axioms actual_complete_born_face
#print axioms remaining_chart
#print axioms actual_remaining_sum
end
end JonesRec.Skein.K811Color2MovingPoleBornFixedReadout811
