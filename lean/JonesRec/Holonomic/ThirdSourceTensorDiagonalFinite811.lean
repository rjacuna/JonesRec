import JonesRec.Holonomic.ThirdSourceTensorDiagonalFamily811
import JonesRec.Holonomic.ThirdSourceTensorTransport811

/-! Unconditional actual finite transport for the 54 original lower-node
coordinates. Their coefficient identity has no flux, hence neither face
contributes; the actual finite source is retained through its terminal k2=n. -/
namespace JonesRec.Holonomic.ThirdSourceTensorDiagonalFinite811
open ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCanonicalBinding811
open ThirdSourceTensorOriginalBinding811 ThirdSourceTensorDiagonalRows811
open ThirdSourceTensorDiagonalFamily811 ThirdSourceTensorTransport811
open ThirdSourceMoments811 ThirdSourceOriginalConnection811 ThirdCoupledSource811
open ThirdEndpointSource811
open scoped Matrix Kronecker BigOperators
noncomputable section
variable {K : Type*} [Field K]

private theorem reindex_mul {m n p m' n' p' : Type*} [Fintype n] [Fintype n']
    (er : m ≃ m') (ei : n ≃ n') (ec : p ≃ p') (A : Matrix m n K) (B : Matrix n p K) :
    Matrix.reindex er ec (A*B)=Matrix.reindex er ei A*Matrix.reindex ei ec B := by
  simp only [Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv A B er.symm ei.symm ec.symm).symm

def diagonalAction (v N Z : K) : Matrix (Fin 130) (Fin 130) K :=
  fullTransport (normalizedLeaf v N Z)
    (diagonal v N Z • (1 : Matrix (Fin 65) (Fin 65) K))

theorem actual_coefficient_row (v N Y Z : K) (h : ThirdSourceIndex811.Regular v N Y Z)
    (hl : ThirdSourceIndex811.leafFlat v N Z 1 1 ≠ 0) (i : Fin 27) (e : Fin 2) :
    (selectedMatrix130 v N Y*originalConnection44 v N Y Z) (rowsEquiv (lowerRows i,e)) =
      (diagonalAction v N Z*selectedMatrix130 v N Y) (rowsEquiv (lowerRows i,e)) := by
  have hleft : Matrix.reindex rowsEquiv.symm sourceEquiv.symm
      (selectedMatrix130 v N Y*originalConnection44 v N Y Z) =
      (coreSelected v N Y*coreThird v N Y Z) ⊗ₖ normalizedLeaf v N Z := by
    rw [reindex_mul rowsEquiv.symm sourceEquiv.symm sourceEquiv.symm,actual_selected_kronecker,actual_third_kronecker v N Y Z h hl,
      ←Matrix.mul_kronecker_mul]
    simp
  have hright : Matrix.reindex rowsEquiv.symm sourceEquiv.symm
      (diagonalAction v N Z*selectedMatrix130 v N Y) =
      (diagonal v N Z • coreSelected v N Y) ⊗ₖ normalizedLeaf v N Z := by
    rw [reindex_mul rowsEquiv.symm rowsEquiv.symm sourceEquiv.symm,actual_selected_kronecker]
    simp only [diagonalAction,fullTransport,←Matrix.reindex_symm,Equiv.symm_apply_apply]
    rw [←Matrix.mul_kronecker_mul]
    simp [Matrix.smul_mul]
  funext d
  rcases sourceEquiv.surjective d with ⟨⟨s,f⟩,rfl⟩
  have l:=congrArg (fun M => M (lowerRows i,e) (s,f)) hleft
  have r:=congrArg (fun M => M (lowerRows i,e) (s,f)) hright
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,
    Matrix.kronecker_apply] at l r
  rw [l,r]
  congr 1
  simpa only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul] using
    ThirdSourceTensorDiagonalFamily811.actual_coefficient_row v N Y Z i s

theorem actual_quotient_row_shift (v : K) [Ore.QGeneric v] (n k3 : ℕ) (h3 : k3<n)
    (i : Fin 27) (e : Fin 2) :
    actualQuotient130 v n (k3+1) (rowsEquiv (lowerRows i,e)) =
      (diagonalAction v (v^n) ((v^k3)^2)).mulVec
        (actualQuotient130 v n k3) (rowsEquiv (lowerRows i,e)) := by
  unfold actualQuotient130
  rw [Matrix.mulVec_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k2 hk2
  rw [actual_original_source_k3 v n k2 k3 h3,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact congrArg (fun row : Fin 44 → K => dotProduct row (serializedSource44 v n k2 k3))
    (actual_coefficient_row v (v^n) ((v^k2)^2) ((v^k3)^2)
      (ThirdSourceIndex811.regular_at v n k2 k3 h3)
      (actual_leaf_diagonal_ne v n k2 k3 h3) i e)

#print axioms actual_coefficient_row
#print axioms actual_quotient_row_shift
end
end JonesRec.Holonomic.ThirdSourceTensorDiagonalFinite811
