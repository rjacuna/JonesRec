import JonesRec.Holonomic.ShiftGenerating
import JonesRec.Holonomic.MultiShiftGenerating

/-! Retain the exact boundary generating series in a shifted source relation.
The boundary must be annihilated before uniform Taylor specialization. -/
namespace JonesRec.Holonomic
open Polynomial
open scoped LaurentPolynomial
noncomputable section

theorem latticePushforward_inhomogeneous_relation
    {R K G ι κ : Type*} [CommRing R] [CommRing K] [AddCommGroup G]
    [Fintype ι] [Fintype κ]
    (φ : R →+* K) (ψ : G →+ ℤ) (shift : κ → G) (c : ι → κ → R)
    (source : ι → AddMonoidAlgebra K G) (boundary : AddMonoidAlgebra K G)
    (hlocal : ∀ k, ∑ i, ∑ l, φ (c i l) * (source i).coeff (k + shift l) =
      boundary.coeff k) :
    ∀ k : ℤ, ∑ i, ∑ l, φ (c i l) *
      (latticePushforward ψ (source i)).coeff (k + ψ (shift l)) =
        (latticePushforward ψ boundary).coeff k := by
  classical
  have hgroup : (∑ i, ∑ l, AddMonoidAlgebra.single (-shift l) (φ (c i l)) *
      source i) = boundary := by
    apply AddMonoidAlgebra.coeff_injective
    ext k
    simpa only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_neg, add_comm] using hlocal k
  have hmap := congrArg (AddMonoidAlgebra.mapDomainRingHom K ψ) hgroup
  simp only [map_sum, map_mul] at hmap
  intro k
  have hcoeff := congrArg (fun f : K[T;T⁻¹] => f.coeff k) hmap
  simpa only [AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, map_neg, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_neg, add_comm, latticePushforward] using hcoeff

theorem laurent_relation_of_inhomogeneous_shifted_relation
    {R K ι κ : Type*} [CommRing R] [CommRing K] [Fintype ι] [Fintype κ]
    (φ : R →+* K) (shift : κ → ℤ) (L : ℤ) (hL : ∀ l, shift l ≤ L)
    (c : ι → κ → R) (source : ι → K[T;T⁻¹]) (boundary : K[T;T⁻¹])
    (hlocal : ∀ k : ℤ, ∑ i, ∑ l, φ (c i l) * (source i).coeff (k + shift l) =
      boundary.coeff k) :
    ∑ i, Polynomial.toLaurent ((shiftCoefficient shift L (c i)).map φ) * source i =
      LaurentPolynomial.T L * boundary := by
  apply LaurentPolynomial.ext
  intro k
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  rw [show -L+k = k-L by omega]
  have h := hlocal (k-L)
  convert h using 1
  simp only [shiftCoefficient, Polynomial.map_sum, Polynomial.map_monomial,
    map_sum, Polynomial.toLaurent_C_mul_T, Finset.sum_mul,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single_mul_apply]
  congr 2
  rw [Int.toNat_of_nonneg (by have := hL l; omega)]
  omega

end
end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.laurent_relation_of_inhomogeneous_shifted_relation
