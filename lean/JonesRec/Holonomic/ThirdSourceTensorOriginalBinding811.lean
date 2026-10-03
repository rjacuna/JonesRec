import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
import JonesRec.Holonomic.ThirdSourceOriginalConnection811

/-! Actual third source matrix through its existing original node/leaf law.
The only additional guard is a nonzero leaf diagonal; it follows from the
strict actual third-index range, independently of source zero or Ann. -/
namespace JonesRec.Holonomic.ThirdSourceTensorOriginalBinding811
open QSeries QSeries.RacahNewton
open ThirdSourceIndex811 ThirdSourceOriginalConnection811 ThirdEndpointBinding811
open ThirdSourceTensorCanonicalBinding811
open scoped Kronecker
noncomputable section
variable {K : Type*} [Field K]

def normalizedLeaf (v N Z : K) : Matrix (Fin 2) (Fin 2) K :=
  fun e f => leafFlat v N Z e f/leafFlat v N Z 1 1

def coreThird (v N Y Z : K) : Matrix (Fin 22) (Fin 22) K :=
  fun r s => if (coreBits r).1=(coreBits s).1 then
    indexFactor v N Z*nodeFlat v N Y Z (coreBits r).2 (coreBits s).2*leafFlat v N Z 1 1
    else 0

theorem tail_bits_pair (i e : Fin 2) :
    Boundary13State811.tailBits (finProdFinEquiv (i,e))=(i,e) := by
  fin_cases i <;> fin_cases e <;> decide

theorem tail_pair (v N Y Z : K) (h : Regular v N Y Z) (i j e f : Fin 2) :
    originalTail4 v N Y Z (finProdFinEquiv (i,e)) (finProdFinEquiv (j,f)) =
      indexFactor v N Z*nodeFlat v N Y Z i j*leafFlat v N Z e f := by
  rw [original_tail_binding v N Y Z h]
  simp only [flatTail]
  rw [tail_bits_pair,tail_bits_pair]

theorem actual_third_pair (v N Y Z : K) (h : Regular v N Y Z)
    (hl : leafFlat v N Z 1 1 ≠ 0) (r s : Fin 22) (e f : Fin 2) :
    originalConnection44 v N Y Z (finProdFinEquiv (r,e)) (finProdFinEquiv (s,f)) =
      coreThird v N Y Z r s*normalizedLeaf v N Z e f := by
  rw [flat_pair,flat_pair]
  simp only [originalConnection44,rowCoordinates,Equiv.symm_apply_apply]
  rw [tail_pair v N Y Z h]
  by_cases hc : (coreBits r).1=(coreBits s).1
  · simp only [if_pos hc,coreThird,normalizedLeaf]
    field_simp [hl] <;> ring
  · simp [hc,coreThird]

theorem actual_third_kronecker (v N Y Z : K) (h : Regular v N Y Z)
    (hl : leafFlat v N Z 1 1 ≠ 0) :
    Matrix.reindex (finProdFinEquiv : Fin 22 × Fin 2 ≃ Fin 44).symm
      (finProdFinEquiv : Fin 22 × Fin 2 ≃ Fin 44).symm (originalConnection44 v N Y Z) =
        coreThird v N Y Z ⊗ₖ normalizedLeaf v N Z := by
  ext ⟨r,e⟩ ⟨s,f⟩
  simpa only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Matrix.kronecker_apply] using
    actual_third_pair v N Y Z h hl r s e f

theorem actual_leaf_diagonal_ne (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    leafFlat v (v^n) ((v^k3)^2) 1 1 ≠ 0 := by
  have h:=ThirdSourceIndex811.regular_at v n k2 k3 hk
  have hc : v^2*(v^n)^2-(v^k3)^2 ≠ 0 := by
    rw [←pow_mul,←pow_mul,←pow_add]
    exact power_difference_ne v _ _ (by omega)
  change (v^2*(v^n)^2-(v^k3)^2)*(v^4*(v^n)^2*(v^k3)^2-1)/
    ((v^n)^2*(v^k3)^2*v*(v^2-1)^2) ≠ 0
  exact div_ne_zero (mul_ne_zero hc h.mixed)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.N_ne) h.x3_ne) h.v_ne)
      (pow_ne_zero _ h.quantum))

#print axioms actual_third_kronecker
#print axioms actual_leaf_diagonal_ne
end
end JonesRec.Holonomic.ThirdSourceTensorOriginalBinding811
