import JonesRec.Skein.K811Color2MovingPoleRetainedAffine811

/-! Exact full-row partial fractions: constant and original mixed pole,
plus one explicitly retained future pole. No source relation is assumed. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornPartialFractions811
open Holonomic K811Color2MovingPoleRetainedAffine811
open K811Color2MovingPoleBornCommon811 K811Color2MovingPoleBornRows811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

def futurePoint (v N : K) : K := v^4*N^2
def mixedPoint (v N : K) : K := 1/(v^4*N^2)
def regularPart (v N : K) (j : Fin 11) : K :=
  (if j=10 then childCoefficient v N else 0)-v*retainedLinearPart v N j
def residueNumerator (v N : K) (j : Fin 11) : K :=
  v*(retainedIntercept v N j+retainedLinearPart v N j*futurePoint v N)
def constantRow (v N : K) (j : Fin 11) : K :=
  constantCoefficient v N*regularPart v N j
def mixedRow (v N : K) (j : Fin 11) : K :=
  poleCoefficient v N*regularPart v N j+
    poleCoefficient v N*residueNumerator v N j/(futurePoint v N-mixedPoint v N)
def futureRow (v N : K) (j : Fin 11) : K :=
  constantCoefficient v N*residueNumerator v N j+
    poleCoefficient v N*residueNumerator v N j/(futurePoint v N-mixedPoint v N)

private theorem partial_fraction (C P v a d t u b Y : K)
    (hm : Y-b≠0) (hf : u-Y≠0) (hs : u-b≠0) :
    (C+P/(Y-b))*(v*((a+d*Y)/(u-Y))+t) =
      C*(t-v*d)+(P*(t-v*d)+P*(v*(a+d*u))/(u-b))/(Y-b) +
        (C*(v*(a+d*u))+P*(v*(a+d*u))/(u-b))/(u-Y) := by
  field_simp [hm,hf,hs]
  <;> ring

/-- The two poles are distinct on every actual color. -/
theorem pole_separation (v : K) [Ore.QGeneric v] (n : ℕ) :
    futurePoint v (v^n)-mixedPoint v (v^n)≠0 := by
  have h := ChannelPoleRegularity.negative_denominator_ne v n (n+2) 2 (by omega)
  have he : v^(2*(n+2))=v^4*(v^n)^2 := by
    rw [show 2*(n+2)=n*2+4 by omega,pow_add,pow_mul]
    ring
  rw [he] at h
  exact h

/-- All eleven retained coordinates, including both child contributions. -/
theorem actual_row (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) (j : Fin 11) :
    retainedRow v (v^n) (v^k) j =
      constantRow v (v^n) j+
        mixedRow v (v^n) j/((v^k)^2-mixedPoint v (v^n))+
        futureRow v (v^n) j/(futurePoint v (v^n)-(v^k)^2) := by
  have hm : (v^k)^2-mixedPoint v (v^n)≠0 := by
    unfold mixedPoint
    rw [show (v^k)^2=v^(2*k) by rw [← pow_mul,Nat.mul_comm]]
    exact ChannelPoleRegularity.negative_denominator_ne v n k 2 (by omega)
  have hf : futurePoint v (v^n)-(v^k)^2≠0 := by
    unfold futurePoint
    rw [← pow_mul,← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)
  have hs : ThirdEndpointSource811.originalShape v (v^n) ((v^k)^2) 1 =
      1/((v^k)^2-mixedPoint v (v^n)) := by
    rw [ThirdEndpointSource811.original_shape_binding]
    simp [ThirdEndpointSource811.originalIncident,Boundary13State811.shape,mixedPoint]
  rw [actual_retained_row v n k hk j,← actual_common v n k hk,
    actual_common_shape v n k hk,hs]
  unfold constantRow mixedRow futureRow regularPart residueNumerator
  simp only [mul_one_div]
  exact partial_fraction _ _ _ _ _ _ _ _ _ hm hf (pole_separation v n)

/-- Each full retained coordinate lands in two existing moments and one
explicit future-pole sum; no future-pole reduction is assumed. -/
theorem actual_coordinate_sum (n : ℕ) (j : Fin 11) :
    (∑ k ∈ Finset.range (n+1),
      retainedRow ActualMomentSource811.v (ActualMomentSource811.v^n)
        (ActualMomentSource811.v^k) j *
        ThirdEndpointSource811.born3Source ActualMomentSource811.v n k j) =
    constantRow ActualMomentSource811.v (ActualMomentSource811.v^n) j *
      ActualMomentSource811.bornMoments55 n (finProdFinEquiv ((0 : Fin 5),j)) +
    mixedRow ActualMomentSource811.v (ActualMomentSource811.v^n) j *
      ActualMomentSource811.bornMoments55 n (finProdFinEquiv ((2 : Fin 5),j)) +
    futureRow ActualMomentSource811.v (ActualMomentSource811.v^n) j *
      (∑ k ∈ Finset.range (n+1),
        ThirdEndpointSource811.born3Source ActualMomentSource811.v n k j /
          (futurePoint ActualMomentSource811.v (ActualMomentSource811.v^n) -
            (ActualMomentSource811.v^k)^2)) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  unfold ActualMomentSource811.bornMoments55
  simp only [Equiv.symm_apply_apply,ActualMomentSource811.bornShape,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,one_mul]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [actual_row ActualMomentSource811.v n k (by
    have h := Finset.mem_range.mp hk
    omega) j]
  unfold mixedPoint
  ring

#print axioms actual_coordinate_sum
#print axioms pole_separation
#print axioms actual_row
end
end JonesRec.Skein.K811Color2MovingPoleBornPartialFractions811
