import JonesRec.Skein.K811Color2MovingPoleBornMomentAssembly811
import JonesRec.Holonomic.Born3SecondActualBinding811

/-! The literal normalized flux for the remaining future pole. Its shifted
numerator exposes the terminal cancellation factor before evaluation. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornFutureFlux811
open Holonomic K811Color2MovingPoleBornPartialFractions811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

def normalizationPoint (v N : K) : K := v^2*N^2

def flux (v N Y : K) (j : Fin 11) : K :=
  futureRow v N j *
    (1/(futurePoint v N-Y)-1/(futurePoint v N-normalizationPoint v N))

/-- The normalization kills the flux at the next index, not its product
with the singular transport matrix. -/
theorem flux_at_normalization (v N : K) :
    flux v N (normalizationPoint v N) = 0 := by
  ext j
  simp [flux]

def dividedShift (v N Y : K) (j : Fin 11) : K :=
  -(futureRow v N j*v^2) /
    ((futurePoint v N-v^2*Y)*(futurePoint v N-normalizationPoint v N))

/-- The exact factor that must be canceled against the transport matrix
before evaluating Y=N². -/
theorem shifted_factor (v N Y : K)
    (hY : futurePoint v N-v^2*Y ≠ 0)
    (hN : futurePoint v N-normalizationPoint v N ≠ 0) (j : Fin 11) :
    flux v N (v^2*Y) j = (N^2-Y)*dividedShift v N Y j := by
  unfold flux dividedShift normalizationPoint at *
  field_simp [hY,hN]
  <;> ring

theorem actual_normalization_guard (v : K) [Ore.QGeneric v] (n : ℕ) :
    futurePoint v (v^n)-normalizationPoint v (v^n) ≠ 0 := by
  unfold futurePoint normalizationPoint
  rw [← pow_mul,← pow_add,← pow_add]
  exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)

theorem actual_shift_guard (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    futurePoint v (v^n)-v^2*(v^k)^2 ≠ 0 := by
  unfold futurePoint
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)

/-- This includes k=n: the divided shifted flux itself is regular there. -/
theorem actual_shifted_factor (v : K) [Ore.QGeneric v] (n k : ℕ)
    (hk : k≤n) (j : Fin 11) :
    flux v (v^n) ((v^(k+1))^2) j =
      ((v^n)^2-(v^k)^2)*dividedShift v (v^n) ((v^k)^2) j := by
  rw [show (v^(k+1))^2=v^2*(v^k)^2 by rw [pow_succ']; ring]
  exact shifted_factor v (v^n) ((v^k)^2)
    (actual_shift_guard v n k hk) (actual_normalization_guard v n) j

/-- Actual strict-index contraction of this specific flux. -/
theorem actual_interior (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k<n) :
    dotProduct
      (flux v (v^n) ((v^(k+1))^2) ᵥ*
        Born3SecondBinding811.originalMomentK11 v (v^n) ((v^k)^2) -
        flux v (v^n) ((v^k)^2)) (ThirdEndpointSource811.born3Source v n k) =
      dotProduct (flux v (v^n) ((v^(k+1))^2))
        (ThirdEndpointSource811.born3Source v n (k+1)) -
      dotProduct (flux v (v^n) ((v^k)^2))
        (ThirdEndpointSource811.born3Source v n k) := by
  rw [sub_dotProduct, ← Matrix.dotProduct_mulVec,
    ← Born3SecondActualBinding811.actual_original_moment_born3_k2 v n k hk]

#print axioms shifted_factor
#print axioms actual_shifted_factor
#print axioms actual_interior
end
end JonesRec.Skein.K811Color2MovingPoleBornFutureFlux811
