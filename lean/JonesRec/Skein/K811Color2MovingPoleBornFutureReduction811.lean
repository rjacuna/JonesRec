import JonesRec.Skein.K811Color2MovingPoleBornCanceledMatrix811
import JonesRec.Holonomic.TargetClosureBornPrimitive811

/-! Actual finite reduction of the future pole, with both endpoint rows.
The singular matrix is never evaluated before its terminal factor is canceled. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornFutureReduction811
open Holonomic K811Color2MovingPoleBornFutureFlux811
open K811Color2MovingPoleBornPartialFractions811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

def raised (v N Y : K) : Fin 11 → K :=
  dividedShift v N Y ᵥ* K811Color2MovingPoleBornCanceledMatrix811.matrix v N Y

def moment (v N Y : K) : Fin 11 → K := raised v N Y-flux v N Y

theorem actual_raised (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k<n) :
    raised v (v^n) ((v^k)^2) =
      flux v (v^n) ((v^(k+1))^2) ᵥ*
        Born3SecondBinding811.originalMomentK11 v (v^n) ((v^k)^2) := by
  have hi : (v^n)^2-(v^k)^2≠0 := by
    rw [← pow_mul,← pow_mul]
    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)
  have hm : Born3SecondBinding811.originalMomentK11 v (v^n) ((v^k)^2) =
      Born3SecondBinding811.compactK11 v (v^n) ((v^k)^2) := by
    rw [Born3SecondBinding811.original_moment_matrix_binding,
      Born3SecondActualBinding811.original_matrix_at v n k hk,
      Born3SecondActualBinding811.compact_matrix_at v n k hk]
  rw [hm,show (v^(k+1))^2=v^2*(v^k)^2 by rw [pow_succ']; ring]
  exact (K811Color2MovingPoleBornCanceledMatrix811.shifted_product v (v^n) ((v^k)^2)
    hi (actual_shift_guard v n k (by omega)) (actual_normalization_guard v n)).symm

/-- Concrete coefficient relation on the actual finite born source. -/
theorem actual_finite_relation (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), dotProduct (moment v (v^n) ((v^k)^2))
      (ThirdEndpointSource811.born3Source v n k)) +
    dotProduct (flux v (v^n) 1) (ThirdEndpointSource811.born3Source v n 0) -
    dotProduct (raised v (v^n) ((v^n)^2)) (ThirdEndpointSource811.born3Source v n n) = 0 := by
  have h := TargetClosureBornPrimitive811.actual_primitive_relation v n
    (fun k => flux v (v^n) ((v^k)^2))
    (fun k => moment v (v^n) ((v^k)^2))
    (raised v (v^n) ((v^n)^2))
    (fun k hk => by unfold moment; rw [actual_raised v n k hk]) rfl
  simpa only [pow_zero,one_pow] using h

def remaining (v N Y : K) (j : Fin 11) : K :=
  raised v N Y j + futureRow v N j/(futurePoint v N-normalizationPoint v N)

theorem row_decomposition (v N Y : K) (j : Fin 11) :
    futureRow v N j/(futurePoint v N-Y) = remaining v N Y j-moment v N Y j := by
  simp only [remaining,moment,Pi.sub_apply,flux]
  ring

/-- The future-pole sum is reduced to a new rational row and two explicit
endpoint contributions. No endpoint vanishing or Ann premise is used. -/
theorem actual_future_reduction (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), dotProduct
      (fun j => futureRow v (v^n) j/(futurePoint v (v^n)-(v^k)^2))
      (ThirdEndpointSource811.born3Source v n k)) =
    (∑ k ∈ Finset.range (n+1), dotProduct (remaining v (v^n) ((v^k)^2))
      (ThirdEndpointSource811.born3Source v n k)) +
    dotProduct (flux v (v^n) 1) (ThirdEndpointSource811.born3Source v n 0) -
    dotProduct (raised v (v^n) ((v^n)^2)) (ThirdEndpointSource811.born3Source v n n) := by
  have hd (Y : K) : (fun j => futureRow v (v^n) j/(futurePoint v (v^n)-Y)) =
      remaining v (v^n) Y-moment v (v^n) Y := by
    funext j
    exact row_decomposition v (v^n) Y j
  simp_rw [hd,sub_dotProduct]
  rw [Finset.sum_sub_distrib]
  have h := actual_finite_relation v n
  linear_combination -h

/-- Common factor after removing the shifted future denominator. -/
def raisedFactor (v N Y : K) : K :=
  -(v^4*N^2*Y-1)/
    ((futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2))

private theorem cancel_node (R q x Y a b c : K) (hq : q≠0) (hx : x-Y≠0) :
    (-R*q/((q*(x-Y))*a))*((x-Y)*b/c) = R*(-b/(a*c)) := by
  by_cases ha : a=0
  · simp [ha]
  by_cases hc : c=0
  · simp [hc]
  field_simp [hq,hx,ha,hc]
  <;> ring

/-- The node factor removes the shifted future pole before summation. -/
theorem divided_node (v N Y : K) (hv : v≠0)
    (hx : normalizationPoint v N-Y≠0) (j : Fin 11) :
    dividedShift v N Y j * Born3SecondBinding811.nodeD v N Y =
      futureRow v N j * raisedFactor v N Y := by
  have he : futurePoint v N-v^2*Y=v^2*(normalizationPoint v N-Y) := by
    unfold futurePoint normalizationPoint
    ring
  unfold dividedShift Born3SecondBinding811.nodeD raisedFactor
  rw [he]
  simpa only [normalizationPoint,neg_mul] using
    cancel_node (futureRow v N j) (v^2) (normalizationPoint v N) Y
      (futurePoint v N-normalizationPoint v N) (v^4*N^2*Y-1)
      (N^2*Y*v*(v^2-1)^2) (pow_ne_zero 2 hv) hx

theorem actual_divided_node (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n)
    (j : Fin 11) :
    dividedShift v (v^n) ((v^k)^2) j *
      Born3SecondBinding811.nodeD v (v^n) ((v^k)^2) =
      futureRow v (v^n) j * raisedFactor v (v^n) ((v^k)^2) := by
  apply divided_node v (v^n) ((v^k)^2) Ore.QGeneric.ne_zero
  unfold normalizationPoint
  rw [← pow_mul,← pow_mul,← pow_add]
  exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)

#print axioms actual_divided_node
#print axioms actual_finite_relation
#print axioms actual_future_reduction
end
end JonesRec.Skein.K811Color2MovingPoleBornFutureReduction811
