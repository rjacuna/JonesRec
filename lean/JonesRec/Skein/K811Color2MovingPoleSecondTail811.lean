import JonesRec.Skein.K811Color2MovingPoleSecondFinite811

/-! Exact two-class decomposition of the remaining general tail row. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondTail811
open Holonomic K811Color2MovingPoleSecondTransport811
open K811Color2MovingPoleBornReducedReadout811
open K811Color2MovingPoleBornFutureFlux811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

def headFactor (v N Y Z : K) : K :=
  (ThirdSourceIndex811.nodeFlat v N Z Y) 0 0

def crossFactor (v N Y Z : K) : K :=
  (ThirdSourceIndex811.nodeFlat v N Z Y) 0 1

/-- Four tail columns reduce to two column sums. This is the general node,
not the node specialized to the born endpoint. -/
theorem tail_column_sum (v N Y Z : K) (d : Fin 4) :
    (∑ t : Fin 4, tail v N Y Z t d) =
    if d<2 then headFactor v N Y Z else
      crossFactor v N Y Z + Born3SecondBinding811.nodeD v N Y := by
  fin_cases d <;>
    simp [tail,SecondSourceDirectVolume811.tailNodeMatrix,
      Boundary13State811.tailBits,ThirdSourceIndex811.nodeFlat,
      ChannelState811.upper,headFactor,crossFactor,
      Born3SecondBinding811.nodeD,Fin.sum_univ_succ]

/-- The last two tail columns contain the already completed born row and
one explicit off-diagonal contribution. The first two retain the head term. -/
theorem actual_raised_split (v : K) [Ore.QGeneric v] (n k k3 : ℕ)
    (hk : k≤n) (j : Fin 11) (d : Fin 4) :
    raised44 v (v^n) ((v^k)^2) ((v^k3)^2) (j,d) =
    if d<2 then
      (dividedShift v (v^n) ((v^k)^2) ᵥ* core v (v^n) ((v^k)^2)) j *
        headFactor v (v^n) ((v^k)^2) ((v^k3)^2)
    else
      (dividedShift v (v^n) ((v^k)^2) ᵥ* core v (v^n) ((v^k)^2)) j *
        crossFactor v (v^n) ((v^k)^2) ((v^k3)^2) +
      simplifiedRaised v (v^n) ((v^k)^2) j := by
  rw [raised44,tail_column_sum]
  split_ifs
  · rfl
  · rw [mul_add]
    congr 1
    simp only [Matrix.vecMul,dotProduct,Finset.sum_mul,
      simplifiedRaised,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (dividedShift v (v^n) ((v^k)^2) i *
          Born3SecondBinding811.nodeD v (v^n) ((v^k)^2)) *
          core v (v^n) ((v^k)^2) i j := by ring
      _ = _ := by
        rw [K811Color2MovingPoleBornFutureReduction811.actual_divided_node v n k hk i]
        ring

private theorem cancel_cross (R q x Y gap D c : K)
    (hq : q≠0) (hx : x-Y≠0) :
    (-R*q/((q*x-q*Y)*gap))*((x-Y)*c/D) = -R*c/(gap*D) := by
  by_cases hg : gap=0
  · simp [hg]
  by_cases hd : D=0
  · simp [hd]
  have he : q*x-q*Y=q*(x-Y) := by ring
  rw [he]
  field_simp [hq,hx,hg,hd]

def reducedCrossFactor (v N Y Z : K) : K :=
  -(v^2*N^2-Z) /
    ((K811Color2MovingPoleBornPartialFractions811.futurePoint v N-normalizationPoint v N)*
      (N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))

/-- The off-diagonal term loses its shifted future pole before evaluation. -/
theorem actual_divided_cross (v : K) [Ore.QGeneric v] (n k k3 : ℕ)
    (hk : k≤n) (i : Fin 11) :
    dividedShift v (v^n) ((v^k)^2) i *
      crossFactor v (v^n) ((v^k)^2) ((v^k3)^2) =
    K811Color2MovingPoleBornPartialFractions811.futureRow v (v^n) i *
      reducedCrossFactor v (v^n) ((v^k)^2) ((v^k3)^2) := by
  have hv : v^2≠0 := pow_ne_zero _ (Ore.QGeneric.ne_zero (q := v))
  have hx : v^2*(v^n)^2-(v^k)^2≠0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)
  have hc := cancel_cross
    (K811Color2MovingPoleBornPartialFractions811.futureRow v (v^n) i)
    (v^2) (v^2*(v^n)^2) ((v^k)^2)
    (K811Color2MovingPoleBornPartialFractions811.futurePoint v (v^n)-normalizationPoint v (v^n))
    ((v^n)^2*(v^k)^2*(v^k3)^2*v*(v^2-1)^2*(v^6*(v^n)^4-1))
    (v^2*(v^n)^2-(v^k3)^2) hv hx
  have he : v^2*(v^2*(v^n)^2)=v^4*(v^n)^2 := by ring
  simp [dividedShift,crossFactor,ThirdSourceIndex811.nodeFlat,
    ChannelState811.upper,Matrix.cons_val_zero,Matrix.cons_val_one,
    K811Color2MovingPoleBornPartialFractions811.futurePoint,he,
    reducedCrossFactor,mul_neg,neg_mul,mul_div_assoc] at hc ⊢
  rw [hc]
  ring

/-- Off-diagonal contraction uses the same retained core as the born chart,
with the future pole removed from its scalar factor. -/
theorem actual_cross_row (v : K) [Ore.QGeneric v] (n k k3 : ℕ)
    (hk : k≤n) (j : Fin 11) :
    (dividedShift v (v^n) ((v^k)^2) ᵥ* core v (v^n) ((v^k)^2)) j *
      crossFactor v (v^n) ((v^k)^2) ((v^k3)^2) =
    reducedCrossFactor v (v^n) ((v^k)^2) ((v^k3)^2) *
      (K811Color2MovingPoleBornPartialFractions811.futureRow v (v^n) ᵥ*
        core v (v^n) ((v^k)^2)) j := by
  simp only [Matrix.vecMul,dotProduct,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (dividedShift v (v^n) ((v^k)^2) i *
          crossFactor v (v^n) ((v^k)^2) ((v^k3)^2)) *
          core v (v^n) ((v^k)^2) i j := by ring
    _ = _ := by rw [actual_divided_cross v n k k3 hk i]; ring

#print axioms actual_cross_row
#print axioms actual_divided_cross
#print axioms tail_column_sum
#print axioms actual_raised_split
end
end JonesRec.Skein.K811Color2MovingPoleSecondTail811
