import JonesRec.Holonomic.SecondSourceTwoPrimitiveCanonical811

/-! Actual finite flux transport for every coefficient row in the two-primitive
span. Coefficients are arbitrary: this proves source transport rather than
assuming any source relation or annihilation. Serialized flux coefficients
and the third-axis local matrix certificate are separate obligations. -/
namespace JonesRec.Holonomic.ThirdSourceCanonicalFlux811
open ThirdEndpointSource811 SecondSourceTwoPrimitive811 SecondSourceTwoPrimitiveCanonical811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def combinedWeight (v N Y Z : K) (a b : Fin 44 → K) : Fin 44 → K :=
  (∑ r : Fin 44, a r • canonicalWeight 0 v N Y Z r)+
    ∑ r : Fin 44, b r • canonicalWeight 1 v N Y Z r

def combinedUpper (v N Z : K) (a b : Fin 44 → K) : Fin 44 → K :=
  (∑ r : Fin 44, a r • canonicalProduct 0 v N (N^2) Z r)+
    ∑ r : Fin 44, b r • canonicalProduct 1 v N (N^2) Z r

def combinedLower (v N : K) (a b : Fin 44 → K) : Fin 44 → K :=
  primitive 0 v N 1 • a+primitive 1 v N 1 • b

theorem actual_finite_flux (v : K) [Ore.QGeneric v] (n k3 : ℕ) (a b : Fin 44 → K) :
    (∑ k2 ∈ Finset.range (n+1), dotProduct
      (combinedWeight v (v^n) ((v^k2)^2) ((v^k3)^2) a b)
      (serializedSource44 v n k2 k3))=
    dotProduct (combinedUpper v (v^n) ((v^k3)^2) a b) (serializedSource44 v n n k3)-
      dotProduct (combinedLower v (v^n) a b) (serializedSource44 v n 0 k3) := by
  classical
  simp only [combinedWeight,combinedUpper,combinedLower,add_dotProduct,sum_dotProduct,
    smul_dotProduct,smul_eq_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.range (n+1))]
  simp_rw [← Finset.mul_sum,SecondSourceTwoPrimitiveCanonical811.actual_finite,
    actualFlux,actualPrimitive,pow_zero,one_pow]
  simp only [mul_sub,Finset.sum_sub_distrib]
  simp only [dotProduct,Finset.mul_sum]
  simp only [mul_assoc,mul_left_comm]
  ring

#print axioms actual_finite_flux
end
end JonesRec.Holonomic.ThirdSourceCanonicalFlux811
