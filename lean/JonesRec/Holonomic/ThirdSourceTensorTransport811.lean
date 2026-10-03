import JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
import JonesRec.Holonomic.ThirdSourceTensorOriginalBinding811
import JonesRec.Holonomic.ThirdSourceTensorCoefficientAssembly
import JonesRec.Holonomic.ThirdSourceCanonicalTransport811

/-! Actual finite-source assembly consumes a65-by22 core coefficient certificate.
Auxiliary transports and fluxes are defined factored throughout. The pure core
coefficient identity remains the explicit certificate obligation. -/
namespace JonesRec.Holonomic.ThirdSourceTensorTransport811
open ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCanonicalBinding811
open ThirdSourceTensorOriginalBinding811 ThirdSourceTensorCoefficientAssembly
open ThirdSourceCanonicalTransport811 ThirdSourceCanonicalFlux811
open ThirdSourceMoments811 ThirdEndpointSource811 ThirdCoupledSource811
open scoped Kronecker BigOperators
noncomputable section
variable {K : Type*} [Field K]

abbrev rowsEquiv : Fin 65 × Fin 2 ≃ Fin 130 := finProdFinEquiv
abbrev sourceEquiv : Fin 22 × Fin 2 ≃ Fin 44 := finProdFinEquiv

def fullTransport (leaf : Matrix (Fin 2) (Fin 2) K) (T : Matrix (Fin 65) (Fin 65) K) :
    Matrix (Fin 130) (Fin 130) K := Matrix.reindex rowsEquiv rowsEquiv (T ⊗ₖ leaf)
def fullFlux (leaf : Matrix (Fin 2) (Fin 2) K) (A : Matrix (Fin 65) (Fin 22) K) :
    Matrix (Fin 130) (Fin 44) K := Matrix.reindex rowsEquiv sourceEquiv (A ⊗ₖ leaf)
def weight (kind : Fin 2) (v N Y Z : K) : Matrix (Fin 44) (Fin 44) K :=
  SecondSourceTwoPrimitiveCanonical811.canonicalWeight kind v N Y Z

theorem weight_reindex (kind : Fin 2) (v N Y Z : K) :
    Matrix.reindex sourceEquiv.symm sourceEquiv.symm (weight kind v N Y Z) =
      coreWeight kind v N Y Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext ⟨r,e⟩ ⟨s,f⟩
  simpa only [weight,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Matrix.kronecker_apply,Matrix.one_apply] using
    actual_weight_pair kind v N Y Z r s e f

theorem weightMatrix_product (v N Y Z : K) (A C : Matrix (Fin 130) (Fin 44) K) :
    weightMatrix v N Y Z A C=A*weight 0 v N Y Z+C*weight 1 v N Y Z := by
  ext r s
  simp [weightMatrix,combinedWeight,weight,Matrix.mul_apply,Finset.sum_apply,smul_eq_mul]

private theorem reindex_mul {m n p m' n' p' : Type*} [Fintype n] [Fintype n']
    (er : m ≃ m') (ei : n ≃ n') (ec : p ≃ p') (A : Matrix m n K) (B : Matrix n p K) :
    Matrix.reindex er ec (A*B)=Matrix.reindex er ei A*Matrix.reindex ei ec B := by
  simp only [Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv A B er.symm ei.symm ec.symm).symm
private theorem reindex_add {m n m' n' : Type*} (er : m ≃ m') (ec : n ≃ n')
    (A B : Matrix m n K) :
    Matrix.reindex er ec (A+B)=Matrix.reindex er ec A+Matrix.reindex er ec B := rfl

theorem coefficient_of_core (v N Y Z : K) (h : ThirdSourceIndex811.Regular v N Y Z)
    (hl : ThirdSourceIndex811.leafFlat v N Z 1 1 ≠ 0)
    (T : Matrix (Fin 65) (Fin 65) K) (A C : Matrix (Fin 65) (Fin 22) K)
    (hc : coreSelected v N Y*coreThird v N Y Z =
      T*coreSelected v N Y+A*coreWeight 0 v N Y Z+C*coreWeight 1 v N Y Z) :
    selectedMatrix130 v N Y*ThirdSourceOriginalConnection811.originalConnection44 v N Y Z =
      fullTransport (normalizedLeaf v N Z) T*selectedMatrix130 v N Y+
        weightMatrix v N Y Z (fullFlux (normalizedLeaf v N Z) A)
          (fullFlux (normalizedLeaf v N Z) C) := by
  apply (Matrix.reindex rowsEquiv.symm sourceEquiv.symm).injective
  rw [weightMatrix_product,reindex_add,reindex_add]
  rw [reindex_mul rowsEquiv.symm sourceEquiv.symm sourceEquiv.symm,
    reindex_mul rowsEquiv.symm rowsEquiv.symm sourceEquiv.symm,
    reindex_mul rowsEquiv.symm sourceEquiv.symm sourceEquiv.symm,
    reindex_mul rowsEquiv.symm sourceEquiv.symm sourceEquiv.symm]
  rw [actual_selected_kronecker,actual_third_kronecker v N Y Z h hl,
    weight_reindex,weight_reindex]
  simp only [fullTransport,fullFlux,←Matrix.reindex_symm,Equiv.symm_apply_apply]
  simpa only [add_assoc] using two_primitive_lift (coreSelected v N Y) (coreThird v N Y Z)
    T A C (coreWeight 0 v N Y Z) (coreWeight 1 v N Y Z) (normalizedLeaf v N Z) hc

theorem actual_quotient_shift_of_core (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3<n)
    (T : Matrix (Fin 65) (Fin 65) K) (A C : Matrix (Fin 65) (Fin 22) K)
    (hc : ∀ k2≤n,coreSelected v (v^n) ((v^k2)^2)*coreThird v (v^n) ((v^k2)^2) ((v^k3)^2) =
      T*coreSelected v (v^n) ((v^k2)^2)+A*coreWeight 0 v (v^n) ((v^k2)^2) ((v^k3)^2)+
        C*coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2)) :
    actualQuotient130 v n (k3+1)=
      (fullTransport (normalizedLeaf v (v^n) ((v^k3)^2)) T).mulVec (actualQuotient130 v n k3)+
      ((upperMatrix v (v^n) ((v^k3)^2)
          (fullFlux (normalizedLeaf v (v^n) ((v^k3)^2)) A)
          (fullFlux (normalizedLeaf v (v^n) ((v^k3)^2)) C)).mulVec (serializedSource44 v n n k3)-
        (lowerMatrix v (v^n)
          (fullFlux (normalizedLeaf v (v^n) ((v^k3)^2)) A)
          (fullFlux (normalizedLeaf v (v^n) ((v^k3)^2)) C)).mulVec (serializedSource44 v n 0 k3)) := by
  apply actual_quotient_shift v n k3 hk
  intro k2 h2
  exact coefficient_of_core _ _ _ _ (ThirdSourceIndex811.regular_at v n k2 k3 hk)
    (actual_leaf_diagonal_ne v n k2 k3 hk) T A C (hc k2 h2)

#print axioms coefficient_of_core
#print axioms actual_quotient_shift_of_core
end
end JonesRec.Holonomic.ThirdSourceTensorTransport811
