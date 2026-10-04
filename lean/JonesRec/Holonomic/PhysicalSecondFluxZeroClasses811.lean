import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
import JonesRec.Holonomic.PhysicalSecondQuotientContraction811

namespace JonesRec.Holonomic.PhysicalSecondFluxZeroClasses811
open PhysicalSecondPrimitiveData811 PhysicalSecondSelectedM811.Assembly
open scoped BigOperators
variable {K : Type*} [Field K]
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def ZeroColumn (j : Fin 44) : Prop := j=0 ∨ j=1 ∨ j=16 ∨ j=17 ∨ j=24 ∨ j=25 ∨ j=36 ∨ j=37

theorem primitive_zero (v N Y Z : K) (j : Fin 44) (hj : ZeroColumn j) :
    originalPrimitiveRow v N Y Z j = 0 := by
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem selected_zero (v N Y Z : K) (i : Fin 32) (j : Fin 44) (hj : ZeroColumn j) :
    selectedMatrix v N Y Z i j = 0 := by
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> rfl

/-- Exact support reduction of the original44 flux row, valid for any matrix. -/
theorem sparse_contraction (v N Y Z : K) (M : Matrix (Fin 44) (Fin 44) K) (j : Fin 44) :
    (Matrix.vecMul (originalPrimitiveRow v N Y Z) M) j =
      ∑ i : Fin 32, originalPrimitiveRow v N Y Z (sourceRows32 i) * M (sourceRows32 i) j := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [originalPrimitiveRow, sourceRows32]
  simp

/-- The original shifted flux and saved selected matrix give the actual
full source-matrix contraction at every column, including nonzero classes. -/
theorem actual_selected_contraction (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (hk : k2<n) (j : Fin 44) :
    (Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^(k2+1))^2) ((v^k3)^2))
      (SecondSourceAssembly811.serializedMatrix v n k2 k3)) j =
    ∑ i : Fin 32,
      shiftedOriginalPrimitiveRow v (v^n) ((v^k2)^2) ((v^k3)^2) (sourceRows32 i) *
      selectedMatrix v (v^n) ((v^k2)^2) ((v^k3)^2) i j := by
  rw [sparse_contraction]
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_selected_matrix_at v n k2 k3 hk i j]
  unfold shiftedOriginalPrimitiveRow
  have he : (v^(k2+1))^2 = v^2*(v^k2)^2 := by rw [pow_succ]; ring
  rw [he]

theorem actual_transport_zero (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (hk : k2<n) (j : Fin 44) (hj : ZeroColumn j) :
    (Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^(k2+1))^2) ((v^k3)^2))
      (SecondSourceAssembly811.serializedMatrix v n k2 k3)) j = 0 := by
  rw [actual_selected_contraction v n k2 k3 hk j]
  apply Finset.sum_eq_zero
  intro i _
  rw [selected_zero v (v^n) ((v^k2)^2) ((v^k3)^2) i j hj, mul_zero]

theorem actual_local_balance [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n)
    (j : Fin 44) (hj : ZeroColumn j) :
    PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) j =
      PhysicalSecondScalarAssembly811.momentRow v (v^n) ((v^k2)^2)
        (PhysicalSecondQuotientRow811.row v (v^n) ((v^k3)^2)) j +
      (Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^(k2+1))^2) ((v^k3)^2))
        (SecondSourceAssembly811.serializedMatrix v n k2 k3)) j -
      originalPrimitiveRow v (v^n) ((v^k2)^2) ((v^k3)^2) j := by
  rw [actual_transport_zero v n k2 k3 hk j hj,
    primitive_zero v (v^n) ((v^k2)^2) ((v^k3)^2) j hj, add_zero, sub_zero]
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PhysicalSecondQuotientContraction811.actual_class00 v hv n k2 k3 _ (by simp)
  · exact PhysicalSecondQuotientContraction811.actual_class00 v hv n k2 k3 _ (by simp)
  · exact PhysicalSecondQuotientContraction811.actual_class00 v hv n k2 k3 _ (by simp)
  · exact PhysicalSecondQuotientContraction811.actual_class00 v hv n k2 k3 _ (by simp)
  · exact PhysicalSecondQuotientContraction811.actual_class24 v (v^n) ((v^k2)^2) ((v^k3)^2) _ (by simp)
  · exact PhysicalSecondQuotientContraction811.actual_class24 v (v^n) ((v^k2)^2) ((v^k3)^2) _ (by simp)
  · exact PhysicalSecondQuotientContraction811.actual_class24 v (v^n) ((v^k2)^2) ((v^k3)^2) _ (by simp)
  · exact PhysicalSecondQuotientContraction811.actual_class24 v (v^n) ((v^k2)^2) ((v^k3)^2) _ (by simp)

#print axioms actual_local_balance
#print axioms actual_selected_contraction
#print axioms primitive_zero
#print axioms selected_zero
#print axioms sparse_contraction
#print axioms actual_transport_zero
end JonesRec.Holonomic.PhysicalSecondFluxZeroClasses811
