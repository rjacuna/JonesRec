import JonesRec.Skein.K811Color2MovingPoleBornRows811
import JonesRec.Holonomic.ActualMomentSource811

/-! Cancel the apparent future pole in the common born-face coefficient.
The remaining index denominator is the original retained mixed pole. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornCommon811
open Holonomic K811Color2MovingPoleBornRows811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

def compact (v N V : K) : K :=
  (v^2-1)*(v^2*N^2-1)*(v^2*N^2-V^2) /
    (v^2*N^2*(v^4*N^2-1)*(v^6*N^4-1)*(v^4*N^2*V^2-1))

theorem shifted_tail (v N V : K) :
    ThirdEndpointRational811.tailFraction v (v*N) (V^2) 0 =
      v^13*N^6*(v^2-1)*(v^4*N^2-1)*(v^4*N^2-V^2) /
        ((v^4*N^2+1)*(v^10*N^4-1)^2*(v^4*N^2*V^2-1)) := by
  unfold ThirdEndpointRational811.tailFraction
  rw [(ThirdEndpointRational811.tail_factors v (v*N) (V^2)).1,
    (ThirdEndpointRational811.tail_factors v (v*N) (V^2)).2]
  simp only [Matrix.cons_val_zero]
  congr 1 <;> ring

theorem common_eq (v N V : K) (hv : v≠0) (hN : N≠0)
    (ht : v^4*N^2-1≠0) (hc : v^6*N^4-1≠0)
    (hu : v^10*N^4-1≠0) (hp : v^4*N^2+1≠0)
    (hf : v^4*N^2-V^2≠0) (hm : v^4*N^2*V^2-1≠0) :
    common v N V = compact v N V := by
  unfold common
  rw [shifted_tail]
  unfold BornColorCompact811.outside compact
  field_simp [hv,hN,ht,hc,hu,hp,hf,hm]
  <;> ring

/-- All cancellations are justified on the actual finite second-index box. -/
theorem actual_common (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    common v (v^n) (v^k) = compact v (v^n) (v^k) := by
  have ht : v^4*(v^n)^2-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hc : v^6*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hu : v^10*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hp : v^4*(v^n)^2+1≠0 := by
    have h := (ThirdEndpointRational811.regular_at v (n+1) k).color_plus
    have he : v^2*(v^(n+1))^2+1 = v^4*(v^n)^2+1 := by rw [pow_succ]; ring
    rwa [he] at h
  have hf : v^4*(v^n)^2-(v^k)^2≠0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)
  exact common_eq v (v^n) (v^k) Ore.QGeneric.ne_zero
    (pow_ne_zero _ Ore.QGeneric.ne_zero) ht hc hu hp hf
    (ThirdEndpointSource811.original_shape_denominators v n k).1

def constantCoefficient (v N : K) : K :=
  -((v^2-1)*(v^2*N^2-1))/(v^6*N^4*(v^4*N^2-1)*(v^6*N^4-1))
def poleCoefficient (v N : K) : K :=
  (v^2-1)*(v^2*N^2-1)/(v^10*N^6*(v^4*N^2-1))

/-- The common factor itself lies in the original constant/mixed-pole chart. -/
theorem compact_shape (v N V : K) (hv : v≠0) (hN : N≠0)
    (ht : v^4*N^2-1≠0) (hc : v^6*N^4-1≠0)
    (hm : v^4*N^2*V^2-1≠0) :
    compact v N V = constantCoefficient v N + poleCoefficient v N *
      ThirdEndpointSource811.originalShape v N (V^2) 1 := by
  unfold compact constantCoefficient poleCoefficient ThirdEndpointSource811.originalShape
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero]
  field_simp [hv,hN,ht,hc,hm]
  <;> ring

theorem actual_common_shape (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    common v (v^n) (v^k) = constantCoefficient v (v^n) + poleCoefficient v (v^n) *
      ThirdEndpointSource811.originalShape v (v^n) ((v^k)^2) 1 := by
  rw [actual_common v n k hk]
  have ht : v^4*(v^n)^2-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hc : v^6*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  exact compact_shape v (v^n) (v^k) Ore.QGeneric.ne_zero
    (pow_ne_zero _ Ore.QGeneric.ne_zero) ht hc
    (ThirdEndpointSource811.original_shape_denominators v n k).1

/-- Concrete fixed born55 slots for the simplified common factor. -/
theorem actual_common_moment (n : ℕ) (j : Fin 11) :
    (∑ k ∈ Finset.range (n+1),
      common ActualMomentSource811.v (ActualMomentSource811.v^n) (ActualMomentSource811.v^k) *
        ThirdEndpointSource811.born3Source ActualMomentSource811.v n k j) =
    constantCoefficient ActualMomentSource811.v (ActualMomentSource811.v^n) *
      ActualMomentSource811.bornMoments55 n (finProdFinEquiv ((0 : Fin 5),j)) +
    poleCoefficient ActualMomentSource811.v (ActualMomentSource811.v^n) *
      ActualMomentSource811.bornMoments55 n (finProdFinEquiv ((2 : Fin 5),j)) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  have hp (k : ℕ) (hk : k ∈ Finset.range (n+1)) :=
    actual_common_shape ActualMomentSource811.v n k (by have h := Finset.mem_range.mp hk; omega)
  unfold ActualMomentSource811.bornMoments55
  simp only [Equiv.symm_apply_apply,ActualMomentSource811.bornShape,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,one_mul]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hp k hk,ThirdEndpointSource811.original_shape_binding]
  simp only [ThirdEndpointSource811.originalIncident,Boundary13State811.shape,
    Matrix.cons_val_one,Matrix.cons_val_zero]
  ring

#print axioms actual_common_moment
#print axioms compact_shape
#print axioms actual_common_shape
#print axioms shifted_tail
#print axioms common_eq
#print axioms actual_common
end
end JonesRec.Skein.K811Color2MovingPoleBornCommon811
