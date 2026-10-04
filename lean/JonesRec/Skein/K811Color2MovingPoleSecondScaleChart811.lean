import JonesRec.Skein.K811Color2MovingPoleSecondEndpointCancel811

/-! The inverse retained scaling preserves the five-shape chart when its
mixed-pole coefficient is zero. No double mixed pole is introduced. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondScaleChart811
open Holonomic K811Color2MovingPoleBornCubicChart811
open K811Color2MovingPoleBornMatrixChart811 K811Color2MovingPoleBornRankFourChart811
open K811Color2MovingPoleBornDirectChart811 K811Color2MovingPoleSecondResidue811
open K811Color2MovingPoleBornFutureReduction811 K811Color2MovingPoleBornPartialFractions811
open K811Color2MovingPoleBornFutureFlux811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 3000000

def multiplyWeights (p s : K) (w : Fin 5 → K) : Fin 5 → K :=
  ![w 0+p*w 1,w 1,
    p*w 0+p^2*w 1+p/(p-s)*w 3+p/(p-s)^2*w 4,
    -s/(p-s)*w 3-p/(p-s)^2*w 4,-s/(p-s)*w 4]

private theorem multiply_fraction (p s Y a b c d : K)
    (hp : Y-p≠0) (hs : Y-s≠0) (hps : p-s≠0) :
    Y/(Y-p)*(a+b*Y+c/(Y-s)+d/(Y-s)^2) =
      (a+p*b)+b*Y+(p*a+p^2*b+p/(p-s)*c+p/(p-s)^2*d)/(Y-p) +
        (-s/(p-s)*c-p/(p-s)^2*d)/(Y-s)+(-s/(p-s)*d)/(Y-s)^2 := by
  field_simp [hp,hs,hps]
  <;> ring

theorem multiply_chart (v N Y : K) (w : Fin 5 → K) (hw : w 2=0)
    (hp : Y-1/(v^4*N^2)≠0) (hs : Y-1/v^2≠0)
    (hps : 1/(v^4*N^2)-1/v^2≠0) :
    Y/(Y-1/(v^4*N^2))*dotProduct w (shapes v N Y) =
      dotProduct (multiplyWeights (1/(v^4*N^2)) (1/v^2) w) (shapes v N Y) := by
  simp only [dotProduct,Fin.sum_univ_succ]
  dsimp [shapes,multiplyWeights]
  simp only [hw,zero_mul,mul_one,add_zero,mul_one_div]
  simpa only [Fin.sum_univ_zero,zero_div,zero_add,add_zero,add_assoc] using
    multiply_fraction (1/(v^4*N^2)) (1/v^2) Y (w 0) (w 1) (w 3) (w 4) hp hs hps

theorem matrix_mixed_zero (v N : K) (i j : Fin 11) :
    matrixWeights v N i j 2=0 := by
  fin_cases i <;> fin_cases j <;>
    simp [matrixWeights,reducedWeights,coefficientWeights,directWeights,
      incidentWeights,scalarWeights,weights]

theorem core_mixed_zero (v N : K) (j : Fin 11) : coreWeights v N j 2=0 := by
  simp [coreWeights,matrix_mixed_zero]

def inverseScale (v N : K) : K :=
  -(futurePoint v N-normalizationPoint v N)*(v^2-1)^2/v^3

theorem inverse_scale (v N Y : K) (hv : v≠0) (hN : N≠0)
    (hm : v^4*N^2*Y-1≠0) :
    (raisedFactor v N Y)⁻¹ = inverseScale v N * Y/(Y-1/(v^4*N^2)) := by
  have hp : Y-1/(v^4*N^2)≠0 := by
    apply sub_ne_zero.mpr
    intro he
    apply hm
    rw [he]
    field_simp
    ring
  simp only [raisedFactor,inverseScale,inv_div,div_neg]
  field_simp [hv,hN,hm,hp]
  <;> ring

theorem restore_chart (v N Y : K) (w : Fin 5 → K) (hw : w 2=0)
    (hv : v≠0) (hN : N≠0) (hm : v^4*N^2*Y-1≠0)
    (hp : Y-1/(v^4*N^2)≠0) (hs : Y-1/v^2≠0)
    (hps : 1/(v^4*N^2)-1/v^2≠0) :
    dotProduct w (shapes v N Y)/raisedFactor v N Y =
      dotProduct (inverseScale v N • multiplyWeights (1/(v^4*N^2)) (1/v^2) w)
        (shapes v N Y) := by
  rw [smul_dotProduct,smul_eq_mul,← multiply_chart v N Y w hw hp hs hps,
    div_eq_mul_inv,inverse_scale v N Y hv hN hm]
  ring

open K811Color2MovingPoleSecondHead811 K811Color2MovingPoleSecondEndpointCancel811
open K811Color2MovingPoleSecondTail811 K811Color2MovingPoleBornReducedReadout811

def headWeights (v N Z x : K) (j : Fin 11) : Fin 5 → K :=
  inverseScale v N • multiplyWeights (1/(v^4*N^2)) (1/v^2)
    (regularFactor v N • coreWeights v N j +
      residueFactor v N Z • quotientWeights v N x (coreWeights v N j))

/-- The actual head contraction is entirely in the existing five shapes. -/
theorem actual_head_chart (v : K) [Ore.QGeneric v] (n k k3 : ℕ)
    (hk : k≤n) (j : Fin 11) :
    (dividedShift v (v^n) ((v^k)^2) ᵥ* core v (v^n) ((v^k)^2)) j *
      headFactor v (v^n) ((v^k)^2) ((v^k3)^2) =
    dotProduct (headWeights v (v^n) ((v^k3)^2) ((v^(n+1))^2) j)
      (shapes v (v^n) ((v^k)^2)) := by
  have h := RankFourPrimitive811.regular_lattice v n k
  have he : (v^k)^2=v^(2*k) := by rw [← pow_mul,Nat.mul_comm]
  have hp : (v^k)^2-1/(v^4*(v^n)^2)≠0 := by
    simpa only [he] using ChannelPoleRegularity.negative_denominator_ne v n k 2 (by omega)
  have hs : (v^k)^2-1/v^2≠0 := by
    simpa only [he,pow_zero,one_pow,mul_one] using
      ChannelPoleRegularity.negative_denominator_ne v 0 k 1 (by omega)
  have hps : 1/(v^4*(v^n)^2)-1/v^2≠0 := by
    have heq : 1/(v^4*(v^n)^2)-1/v^2 = -(v^2*(v^n)^2-1)/(v^4*(v^n)^2) := by
      field_simp [h.v_ne,h.N_ne]
      <;> ring
    rw [heq]
    exact div_ne_zero (neg_ne_zero.mpr h.color1)
      (mul_ne_zero (pow_ne_zero _ h.v_ne) (pow_ne_zero _ h.N_ne))
  rw [actual_head_without_positive_pole v n k k3 hk j]
  unfold headWeights
  rw [← restore_chart v (v^n) ((v^k)^2) _ (by
    simp [quotientWeights,core_mixed_zero]) h.v_ne h.N_ne h.mixed hp hs hps]
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct]
  rfl

#print axioms actual_head_chart
#print axioms multiply_chart
#print axioms core_mixed_zero
#print axioms inverse_scale
end
end JonesRec.Skein.K811Color2MovingPoleSecondScaleChart811
