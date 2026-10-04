import JonesRec.Skein.K811Color2MovingPoleSecondHead811

/-! Exact residue extraction in the existing five-shape retained chart. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondResidue811
open Holonomic K811Color2MovingPoleBornCubicChart811
open K811Color2MovingPoleBornMatrixChart811 K811Color2MovingPoleBornPartialFractions811
open K811Color2MovingPoleBornFutureReduction811 K811Color2MovingPoleBornReducedReadout811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

def quotientWeights (v N x : K) (w : Fin 5 → K) : Fin 5 → K :=
  ![-w 1,0,w 2/(x-1/(v^4*N^2)),
    w 3/(x-1/v^2)+w 4/(x-1/v^2)^2,w 4/(x-1/v^2)]

/-- Dividing the chart by x-Y preserves its five shapes and leaves exactly
the value of the original chart at x as the coefficient of 1/(x-Y). -/
theorem chart_division (v N x Y : K) (w : Fin 5 → K)
    (hxy : x-Y≠0) (hxp : x-1/(v^4*N^2)≠0) (hxs : x-1/v^2≠0)
    (hyp : Y-1/(v^4*N^2)≠0) (hys : Y-1/v^2≠0) :
    dotProduct w (shapes v N Y)/(x-Y) =
      dotProduct (quotientWeights v N x w) (shapes v N Y) +
        dotProduct w (shapes v N x)/(x-Y) := by
  simp only [dotProduct,Fin.sum_univ_succ]
  dsimp [shapes,quotientWeights]
  field_simp [hxy,hxp,hxs,hyp,hys]
  <;> ring

def coreWeights (v N : K) (j : Fin 11) : Fin 5 → K :=
  ∑ i : Fin 11, futureRow v N i • matrixWeights v N i j

theorem scaled_core_chart (v N Y : K) (h : RankFourPrimitive811.Regular v N Y)
    (hc : v^6*N^4-1≠0) (ha : K811Color2MovingPoleBornDirectChart811.gap v N≠0)
    (j : Fin 11) :
    raisedFactor v N Y*(futureRow v N ᵥ* core v N Y) j =
      dotProduct (coreWeights v N j) (shapes v N Y) := by
  simp only [Matrix.vecMul,dotProduct,Finset.mul_sum]
  change _ = dotProduct (coreWeights v N j) (shapes v N Y)
  rw [coreWeights,sum_dotProduct]
  simp only [smul_dotProduct,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← matrix_chart v N Y h hc ha i j]
  ring

/-- Explicit eleven-entry residue row of the scaled retained contraction. -/
def residueRow (v N x : K) (j : Fin 11) : K :=
  dotProduct (coreWeights v N j) (shapes v N x)

theorem scaled_core_division (v N x Y : K)
    (h : RankFourPrimitive811.Regular v N Y)
    (hc : v^6*N^4-1≠0) (ha : K811Color2MovingPoleBornDirectChart811.gap v N≠0)
    (hxy : x-Y≠0) (hxp : x-1/(v^4*N^2)≠0) (hxs : x-1/v^2≠0)
    (hyp : Y-1/(v^4*N^2)≠0) (hys : Y-1/v^2≠0) (j : Fin 11) :
    raisedFactor v N Y*(futureRow v N ᵥ* core v N Y) j/(x-Y) =
      dotProduct (quotientWeights v N x (coreWeights v N j)) (shapes v N Y) +
        residueRow v N x j/(x-Y) := by
  rw [scaled_core_chart v N Y h hc ha]
  exact chart_division v N x Y (coreWeights v N j) hxy hxp hxs hyp hys

theorem actual_core_division (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n)
    (j : Fin 11) :
    raisedFactor v (v^n) ((v^k)^2)*(futureRow v (v^n) ᵥ* core v (v^n) ((v^k)^2)) j /
      ((v^(n+1))^2-(v^k)^2) =
    dotProduct (quotientWeights v (v^n) ((v^(n+1))^2) (coreWeights v (v^n) j))
      (shapes v (v^n) ((v^k)^2)) +
    residueRow v (v^n) ((v^(n+1))^2) j/((v^(n+1))^2-(v^k)^2) := by
  have he (m : ℕ) : (v^m)^2=v^(2*m) := by rw [← pow_mul,Nat.mul_comm]
  have hm (m : ℕ) : (v^m)^2-1/(v^4*(v^n)^2)≠0 := by
    simpa only [he] using ChannelPoleRegularity.negative_denominator_ne v n m 2 (by omega)
  have hs (m : ℕ) : (v^m)^2-1/v^2≠0 := by
    simpa only [he,pow_zero,one_pow,mul_one] using
      ChannelPoleRegularity.negative_denominator_ne v 0 m 1 (by omega)
  have hc : v^6*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hx : (v^(n+1))^2-(v^k)^2≠0 := by
    rw [he,he]
    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)
  exact scaled_core_division v (v^n) ((v^(n+1))^2) ((v^k)^2)
    (RankFourPrimitive811.regular_lattice v n k) hc
    (K811Color2MovingPoleBornFutureFlux811.actual_normalization_guard v n)
    hx (hm (n+1)) (hs (n+1)) (hm k) (hs k) j

#print axioms actual_core_division
#print axioms scaled_core_division
end
end JonesRec.Skein.K811Color2MovingPoleSecondResidue811
