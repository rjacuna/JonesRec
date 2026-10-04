import JonesRec.Skein.K811Color2MovingPoleSecondScaleChart811

/-! The off-diagonal tail contribution in the existing five-shape chart. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondCrossChart811
open Holonomic K811Color2MovingPoleBornCubicChart811 K811Color2MovingPoleSecondResidue811
open K811Color2MovingPoleSecondScaleChart811 K811Color2MovingPoleSecondTail811
open K811Color2MovingPoleBornFutureReduction811 K811Color2MovingPoleBornPartialFractions811
open K811Color2MovingPoleBornFutureFlux811 K811Color2MovingPoleBornReducedReadout811
open K811Color2MovingPoleSecondEndpointCancel811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 3000000

def divideWeights (p s : K) (w : Fin 5 → K) : Fin 5 → K :=
  ![w 1,0,w 0+p*w 1+w 3/(p-s)+w 4/(p-s)^2,
    -w 3/(p-s)-w 4/(p-s)^2,-w 4/(p-s)]

private theorem divide_fraction (p s Y a b c d : K)
    (hp : Y-p≠0) (hs : Y-s≠0) (hps : p-s≠0) :
    (a+b*Y+c/(Y-s)+d/(Y-s)^2)/(Y-p) =
      b+(a+p*b+c/(p-s)+d/(p-s)^2)/(Y-p) +
        (-c/(p-s)-d/(p-s)^2)/(Y-s)+(-d/(p-s))/(Y-s)^2 := by
  field_simp [hp,hs,hps]
  <;> ring

theorem divide_chart (v N Y : K) (w : Fin 5 → K) (hw : w 2=0)
    (hp : Y-1/(v^4*N^2)≠0) (hs : Y-1/v^2≠0)
    (hps : 1/(v^4*N^2)-1/v^2≠0) :
    dotProduct w (shapes v N Y)/(Y-1/(v^4*N^2)) =
      dotProduct (divideWeights (1/(v^4*N^2)) (1/v^2) w) (shapes v N Y) := by
  simp only [dotProduct,Fin.sum_univ_succ]
  dsimp [shapes,divideWeights]
  simp only [hw,zero_mul,mul_one,mul_one_div]
  simpa only [Fin.sum_univ_zero,zero_div,zero_add,add_zero,add_assoc] using
    divide_fraction (1/(v^4*N^2)) (1/v^2) Y (w 0) (w 1) (w 3) (w 4) hp hs hps

def amplitude (v N Z : K) : K :=
  (v^2*N^2-Z)/(Z*(v^6*N^4-1)*v^4*N^2)

theorem factor_binding (v N Y Z : K) (hv : v≠0) (hN : N≠0) (hY : Y≠0)
    (hZ : Z≠0) (hq : v^2-1≠0) (hc : v^6*N^4-1≠0)
    (hg : futurePoint v N-normalizationPoint v N≠0)
    (hm : v^4*N^2*Y-1≠0) :
    reducedCrossFactor v N Y Z =
      amplitude v N Z*raisedFactor v N Y/(Y-1/(v^4*N^2)) := by
  have hp : Y-1/(v^4*N^2)≠0 := by
    apply sub_ne_zero.mpr
    intro he
    apply hm
    rw [he]
    field_simp
    ring
  unfold reducedCrossFactor amplitude raisedFactor
  field_simp [hv,hN,hY,hZ,hq,hc,hg,hm,hp]
  <;> ring

def crossWeights (v N Z : K) (j : Fin 11) : Fin 5 → K :=
  amplitude v N Z • divideWeights (1/(v^4*N^2)) (1/v^2) (coreWeights v N j)

/-- The actual off-diagonal term has no linear-Y coefficient. -/
theorem actual_cross_chart (v : K) [Ore.QGeneric v] (n k k3 : ℕ)
    (hk : k≤n) (j : Fin 11) :
    (dividedShift v (v^n) ((v^k)^2) ᵥ* core v (v^n) ((v^k)^2)) j *
      crossFactor v (v^n) ((v^k)^2) ((v^k3)^2) =
    dotProduct (crossWeights v (v^n) ((v^k3)^2) j) (shapes v (v^n) ((v^k)^2)) := by
  have h := RankFourPrimitive811.regular_lattice v n k
  have hc : v^6*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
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
  rw [actual_cross_row v n k k3 hk j,
    factor_binding v (v^n) ((v^k)^2) ((v^k3)^2) h.v_ne h.N_ne h.X_ne
      (pow_ne_zero _ (pow_ne_zero _ h.v_ne)) h.quantum hc
      (actual_normalization_guard v n) h.mixed]
  unfold crossWeights
  rw [smul_dotProduct,smul_eq_mul,← divide_chart v (v^n) ((v^k)^2) _
    (core_mixed_zero v (v^n) j) hp hs hps,
    ← scaled_core_chart v (v^n) ((v^k)^2) h hc (actual_normalization_guard v n) j]
  ring

theorem cross_linear_zero (v N Z : K) (j : Fin 11) : crossWeights v N Z j 1=0 := by
  simp [crossWeights,divideWeights]

open K811Color2MovingPoleSecondTransport811 K811Color2MovingPoleSecondFinite811

def raisedWeights (v N Z x : K) (it : Fin 11 × Fin 4) : Fin 5 → K :=
  if it.2<2 then headWeights v N Z x it.1
  else crossWeights v N Z it.1 + coreWeights v N it.1

theorem actual_raised_chart (v : K) [Ore.QGeneric v] (n k k3 : ℕ)
    (hk : k≤n) (it : Fin 11 × Fin 4) :
    raised44 v (v^n) ((v^k)^2) ((v^k3)^2) it =
    dotProduct (raisedWeights v (v^n) ((v^k3)^2) ((v^(n+1))^2) it)
      (shapes v (v^n) ((v^k)^2)) := by
  have hc : v^6*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  rw [actual_raised_split v n k k3 hk it.1 it.2]
  unfold raisedWeights
  split_ifs
  · exact actual_head_chart v n k k3 hk it.1
  · rw [actual_cross_chart v n k k3 hk it.1,add_dotProduct]
    congr 1
    exact scaled_core_chart v (v^n) ((v^k)^2)
      (RankFourPrimitive811.regular_lattice v n k) hc (actual_normalization_guard v n) it.1

def remainingWeights44 (v N Z x : K) (it : Fin 11 × Fin 4) : Fin 5 → K :=
  raisedWeights v N Z x it +
    Pi.single 0 (constantRow v N it.1+futureRow v N it.1/(futurePoint v N-normalizationPoint v N)) +
    Pi.single 2 (mixedRow v N it.1)

/-- All forty-four remaining coefficients use one fixed five-shape chart. -/
theorem actual_remaining_chart44 (v : K) [Ore.QGeneric v] (n k k3 : ℕ)
    (hk : k≤n) (it : Fin 11 × Fin 4) :
    remaining44 v (v^n) ((v^k)^2) ((v^k3)^2) it =
    dotProduct (remainingWeights44 v (v^n) ((v^k3)^2) ((v^(n+1))^2) it)
      (shapes v (v^n) ((v^k)^2)) := by
  unfold remaining44 remainingWeights44
  rw [actual_raised_chart v n k k3 hk it,add_dotProduct,add_dotProduct,
    single_dotProduct,single_dotProduct]
  simp [shapes,mixedPoint]
  ring

#print axioms actual_remaining_chart44
#print axioms actual_cross_chart
#print axioms cross_linear_zero
end
end JonesRec.Skein.K811Color2MovingPoleSecondCrossChart811
