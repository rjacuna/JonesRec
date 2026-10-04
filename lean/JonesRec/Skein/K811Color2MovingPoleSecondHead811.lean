import JonesRec.Skein.K811Color2MovingPoleSecondReadout811

/-! Exact regular-plus-pole decomposition of the general head-tail factor. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondHead811
open Holonomic K811Color2MovingPoleSecondTail811
open K811Color2MovingPoleBornFutureFlux811 K811Color2MovingPoleBornPartialFractions811
open K811Color2MovingPoleBornReducedReadout811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

def regularFactor (v N : K) : K :=
  -v^3/((futurePoint v N-normalizationPoint v N)*(v^2-1)^2)

def residueFactor (v N Z : K) : K :=
  v*(v^4*N^2*Z-1)/((futurePoint v N-normalizationPoint v N)*Z*(v^2-1)^2)

private theorem head_fraction (v N Y Z R : K)
    (hv : v≠0) (hz : Z≠0) (hq : v^2-1≠0)
    (hg : futurePoint v N-normalizationPoint v N≠0)
    (hx : normalizationPoint v N-Y≠0) :
    (-R*v^2/((futurePoint v N-v^2*Y)*(futurePoint v N-normalizationPoint v N))) *
      headFactor v N Y Z =
    R*(regularFactor v N + residueFactor v N Z/(normalizationPoint v N-Y)) := by
  have he : futurePoint v N-v^2*Y=v^2*(normalizationPoint v N-Y) := by
    unfold futurePoint normalizationPoint
    ring
  simp [headFactor,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,
    Matrix.cons_val_zero,regularFactor,residueFactor]
  rw [he]
  field_simp [hv,hz,hq,hg,hx]
  simp only [normalizationPoint]
  ring

/-- The remaining pole is one step beyond the finite second-index range. -/
theorem actual_pole_guard (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    normalizationPoint v (v^n)-(v^k)^2≠0 := by
  unfold normalizationPoint
  rw [← pow_mul,← pow_mul,← pow_add]
  exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)

theorem actual_divided_head (v : K) [Ore.QGeneric v] (n k k3 : ℕ)
    (hk : k≤n) (i : Fin 11) :
    dividedShift v (v^n) ((v^k)^2) i * headFactor v (v^n) ((v^k)^2) ((v^k3)^2) =
    futureRow v (v^n) i * (regularFactor v (v^n) +
      residueFactor v (v^n) ((v^k3)^2)/(normalizationPoint v (v^n)-(v^k)^2)) := by
  simpa only [dividedShift,neg_mul] using head_fraction v (v^n) ((v^k)^2) ((v^k3)^2) (futureRow v (v^n) i)
    Ore.QGeneric.ne_zero (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero))
    (RankFourPrimitive811.regular_lattice v n k).quantum
    (actual_normalization_guard v n) (actual_pole_guard v n k hk)

/-- The full retained contraction has only the displayed scalar pole in
addition to the poles already present in the retained core. -/
theorem actual_head_row (v : K) [Ore.QGeneric v] (n k k3 : ℕ)
    (hk : k≤n) (j : Fin 11) :
    (dividedShift v (v^n) ((v^k)^2) ᵥ* core v (v^n) ((v^k)^2)) j *
      headFactor v (v^n) ((v^k)^2) ((v^k3)^2) =
    (regularFactor v (v^n) +
      residueFactor v (v^n) ((v^k3)^2)/(normalizationPoint v (v^n)-(v^k)^2)) *
      (futureRow v (v^n) ᵥ* core v (v^n) ((v^k)^2)) j := by
  simp only [Matrix.vecMul,dotProduct,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (dividedShift v (v^n) ((v^k)^2) i *
          headFactor v (v^n) ((v^k)^2) ((v^k3)^2)) *
          core v (v^n) ((v^k)^2) i j := by ring
    _ = _ := by rw [actual_divided_head v n k k3 hk i]; ring

#print axioms actual_head_row
#print axioms actual_pole_guard
end
end JonesRec.Skein.K811Color2MovingPoleSecondHead811
