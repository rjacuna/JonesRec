import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811

/-! Actual 22-state contractions retain the original 44-state finite laws,
including their contracted upper face and lower flux. -/
namespace JonesRec.Holonomic.ThirdSourceTensorCoreFinite811
open ThirdSourceTensorCanonicalBinding811 SecondSourceTwoPrimitiveCanonical811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def sourceSlice (v : K) (n k2 k3 : ℕ) (e : Fin 2) : Fin 22 → K :=
  fun s => ThirdEndpointSource811.serializedSource44 v n k2 k3 (finProdFinEquiv (s,e))

theorem weight_contraction (kind : Fin 2) (v N Y Z : K) (r : Fin 22) (e : Fin 2)
    (f : Fin 44 → K) :
    dotProduct (canonicalWeight kind v N Y Z (finProdFinEquiv (r,e))) f =
      dotProduct (coreWeight kind v N Y Z r) (fun s => f (finProdFinEquiv (s,e))) := by
  unfold dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 22 × Fin 2 ≃ Fin 44)]
  simp only [Fintype.sum_prod_type,actual_weight_pair]
  apply Finset.sum_congr rfl
  intro s hs
  simp

theorem product_contraction (kind : Fin 2) (v N Y Z : K) (r : Fin 22) (e : Fin 2)
    (f : Fin 44 → K) :
    dotProduct (canonicalProduct kind v N Y Z (finProdFinEquiv (r,e))) f =
      dotProduct (coreProduct kind v N Y Z r) (fun s => f (finProdFinEquiv (s,e))) := by
  unfold dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 22 × Fin 2 ≃ Fin 44)]
  simp only [Fintype.sum_prod_type,actual_product_pair]
  apply Finset.sum_congr rfl
  intro s hs
  simp

theorem actual_finite (kind : Fin 2) (v : K) [Ore.QGeneric v]
    (n k3 : ℕ) (r : Fin 22) (e : Fin 2) :
    (∑ k2 ∈ Finset.range (n+1), dotProduct
      (coreWeight kind v (v^n) ((v^k2)^2) ((v^k3)^2) r)
      (sourceSlice v n k2 k3 e)) =
    dotProduct (coreProduct kind v (v^n) ((v^n)^2) ((v^k3)^2) r)
      (sourceSlice v n n k3 e) -
        SecondSourceTwoPrimitive811.actualFlux kind v n 0 k3 (finProdFinEquiv (r,e)) := by
  have h := SecondSourceTwoPrimitiveCanonical811.actual_finite kind v n k3 (finProdFinEquiv (r,e))
  simp_rw [weight_contraction,product_contraction] at h
  exact h
#print axioms weight_contraction
#print axioms product_contraction
#print axioms actual_finite
end
end JonesRec.Holonomic.ThirdSourceTensorCoreFinite811
