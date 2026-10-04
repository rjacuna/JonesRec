import JonesRec.Skein.K811Color2MovingPoleSecondFourChart811
import JonesRec.Holonomic.ThirdSourceGuard811
import JonesRec.Holonomic.SecondSourceTwoPrimitiveCanonical811

/-! Guards and finite primitive semantics for the concrete quotient projection.
Coefficient exports are a separate binding obligation. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondProjectionGuards811
open Holonomic ThirdEndpointSource811 SecondSourceTwoPrimitive811
open SecondSourceTwoPrimitiveCanonical811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

def factors (v N Z : K) : Fin 11 → K :=
  ![v,N,v^2*N-1,v^2*N+1,v^3*N^2-1,v^3*N^2+1,v^4*N^2+1,Z,v*N-1,v*N+1,2*Z-1]

theorem actual_factor_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k3 : ℕ) (i : Fin 11) : factors v (v^n) ((v^k3)^2) i≠0 := by
  have h := ThirdSourceGuard811.projection_regular_at v hv n k3
  have he : (v^k3)^2=v^(2*k3) := by rw [← pow_mul,Nat.mul_comm]
  have hz := pow_ne_zero (2*k3) h.v_ne
  have hx : v^4*(v^n)^2+1≠0 := by
    simpa using ThirdSourceGuard811.monomial_add_ne v hv 4 2 0 (by omega) 1 n k3
  fin_cases i <;> simp [factors,he,h.v_ne,h.N_ne,h.color2Minus,h.color2Plus,
    h.oddMinus,h.oddPlus,h.colorMinus,h.colorPlus,h.frame,hz,hx]

/-- Every factored exported denominator is safe once its scalar unit is nonzero.
Binding the exporter polynomial to this product is not assumed here. -/
theorem actual_product_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k3 : ℕ) (powers : Fin 11 → ℕ) (unit : K) (hu : unit≠0) :
    unit*(∏ i : Fin 11, factors v (v^n) ((v^k3)^2) i ^ powers i)≠0 := by
  apply mul_ne_zero hu
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact pow_ne_zero _ (actual_factor_ne v hv n k3 i)

def combinedWeight (a : Fin 2 → Fin 44 → K) (v N Y Z : K) : Fin 44 → K :=
  ∑ kind : Fin 2, ∑ r : Fin 44, a kind r • canonicalWeight kind v N Y Z r

/-- The entire two-primitive correction has its actual finite source meaning,
including both endpoints and n=0. No coefficient or source-zero premise. -/
theorem actual_combined_finite (v : K) [Ore.QGeneric v] (n k3 : ℕ)
    (a : Fin 2 → Fin 44 → K) :
    (∑ k ∈ Finset.range (n+1),
      dotProduct (combinedWeight a v (v^n) ((v^k)^2) ((v^k3)^2))
        (serializedSource44 v n k k3)) =
    ∑ kind : Fin 2, ∑ r : Fin 44, a kind r *
      (dotProduct (canonicalProduct kind v (v^n) ((v^n)^2) ((v^k3)^2) r)
        (serializedSource44 v n n k3)-actualFlux kind v n 0 k3 r) := by
  simp only [combinedWeight,sum_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro kind _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.mul_sum,SecondSourceTwoPrimitiveCanonical811.actual_finite]

#print axioms actual_factor_ne
#print axioms actual_product_ne
#print axioms actual_combined_finite
end
end JonesRec.Skein.K811Color2MovingPoleSecondProjectionGuards811
