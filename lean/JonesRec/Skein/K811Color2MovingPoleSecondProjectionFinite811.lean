import JonesRec.Skein.K811Color2MovingPoleSecondProjectionData811

/-! Actual finite semantics of the exported primitive coefficients. Boundary
rows are defined by the proved canceled source products, so their use requires
no separate rational reconstruction or boundary identity assumption. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondProjectionFinite811
open Holonomic ThirdEndpointSource811 SecondSourceTwoPrimitive811
open SecondSourceTwoPrimitiveCanonical811 K811Color2MovingPoleSecondProjectionGuards811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

def coefficients (v N Z : K) : Fin 2 → Fin 44 → K :=
  ![K811Color2MovingPoleSecondProjectionData811.linearRow v N Z,
    K811Color2MovingPoleSecondProjectionData811.reciprocalRow v N Z]

def correction (v N Y Z : K) : Fin 44 → K :=
  combinedWeight (coefficients v N Z) v N Y Z

def upper (v N Z : K) : Fin 44 → K :=
  ∑ kind : Fin 2, ∑ r : Fin 44,
    coefficients v N Z kind r • canonicalProduct kind v N (N^2) Z r

def lower (v N Z : K) : Fin 44 → K :=
  fun r => ∑ kind : Fin 2, coefficients v N Z kind r * primitive kind v N 1

/-- The concrete correction telescopes against the actual source, including
both boundary rows. No annihilation or coefficient-identity premise. -/
theorem actual_finite (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    (∑ k ∈ Finset.range (n+1),
      dotProduct (correction v (v^n) ((v^k)^2) ((v^k3)^2))
        (serializedSource44 v n k k3)) =
    dotProduct (upper v (v^n) ((v^k3)^2)) (serializedSource44 v n n k3) -
    dotProduct (lower v (v^n) ((v^k3)^2)) (serializedSource44 v n 0 k3) := by
  simp only [correction]
  rw [actual_combined_finite]
  simp only [upper, sum_dotProduct, smul_dotProduct, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [lower, dotProduct, actualFlux, actualPrimitive, pow_zero, one_pow,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

#print axioms actual_finite
end
end JonesRec.Skein.K811Color2MovingPoleSecondProjectionFinite811
