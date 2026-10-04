import JonesRec.Holonomic.PhysicalSecondLocal04Assembly811
import JonesRec.Holonomic.PhysicalSecondQuotientRow811
import JonesRec.Holonomic.PhysicalSecondScalarAssembly811
import JonesRec.Holonomic.PhysicalSecondFluxZeroClasses811
namespace JonesRec.Holonomic.PhysicalSecondClass04Binding811
open PhysicalSecondLocal04Data811
variable {K : Type*} [Field K]
theorem compact_four (v N Y Z : K) (hv : v≠0) (hn : N≠0)
    (ht : v^4*N^2-1≠0) (hy : v^4*N^2*Y-1≠0) (hz : v^4*N^2*Z-1≠0) :
    p2 v N Y Z / p3 v N Y Z =
      FirstAxisColorOne811.remainingColor v N Y Z * FirstAxisColorOne811.c1 v N := by
  have hd : p3 v N Y Z = v^10*N^8*(v^4*N^2-1)*(v^4*N^2*Y-1)*(v^4*N^2*Z-1) := by
    unfold p3
    ring
  rw [hd]
  unfold p2 FirstAxisColorOne811.remainingColor FirstAxisColorOne811.c1 FirstAxisColorOne811.pole ChannelState811Rational.colorEdge
  simp only [zpow_neg,zpow_ofNat]
  field_simp [hv,hn,ht,hy,hz]
  ring

theorem actual_input_four [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) :
    p2 v (v^n) ((v^k2)^2) ((v^k3)^2) / p3 v (v^n) ((v^k2)^2) ((v^k3)^2) =
      PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) 4 := by
  have hn : v^n ≠ 0 := pow_ne_zero _ Ore.QGeneric.ne_zero
  have ht : v^4*(v^n)^2-1≠0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 4 2 0 (by decide) (-1) n k2
  have hc : v^6*(v^n)^4-1≠0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 6 4 0 (by decide) (-1) n k2
  have hy : v^4*(v^n)^2*(v^k2)^2-1≠0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 4 2 2 (by decide) (-1) n k2
  have hz : v^4*(v^n)^2*(v^k3)^2-1≠0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 4 2 2 (by decide) (-1) n k3
  change _ = PhysicalFirstLiteral811.original1 v (v^n) ((v^k2)^2) ((v^k3)^2)
  rw [PhysicalFirstLiteral811.original1_eq _ _ _ _ Ore.QGeneric.ne_zero hn ht hc hy hz]
  exact compact_four _ _ _ _ Ore.QGeneric.ne_zero hn ht hy hz

theorem value1_binding (v N Y Z : K) :
    PhysicalSecondQuotientRow811.value1 v N Z = p5 v N Y Z / p6 v N Y Z := by
  unfold PhysicalSecondQuotientRow811.value1 PhysicalSecondQuotientRow811.numerator1
    PhysicalSecondQuotientRow811.denominator1 p5 p6
  congr 1 <;> ring
theorem value2_binding (v N Y Z : K) :
    PhysicalSecondQuotientRow811.value2 v N Z = p8 v N Y Z / p9 v N Y Z := by
  unfold PhysicalSecondQuotientRow811.value2 PhysicalSecondQuotientRow811.numerator2
    PhysicalSecondQuotientRow811.denominator2 p8 p9
  congr 1 <;> ring
open scoped BigOperators
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem column_four (v N Y Z : K) :
    PhysicalSecondScalarAssembly811.momentRow v N Y (PhysicalSecondQuotientRow811.row v N Z) 4 =
      PhysicalSecondQuotientRow811.value1 v N Z +
      PhysicalSecondQuotientRow811.value2 v N Z * (p11 v N Y Z / p12 v N Y Z) := by
  unfold PhysicalSecondScalarAssembly811.momentRow
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [PhysicalSecondQuotientRow811.row, ThirdSourceMoments811.selectedMatrix130,
    ThirdSourceMoments811.momentCoordinates, ThirdSourceMoments811.originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,
    ThirdSourceMoments811.literalDenominator,p11,p12,sub_eq_add_neg,add_comm]

theorem actual_four_moment [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) :
    PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) 4 =
      PhysicalSecondScalarAssembly811.momentRow v (v^n) ((v^k2)^2)
        (PhysicalSecondQuotientRow811.row v (v^n) ((v^k3)^2)) 4 := by
  rw [← actual_input_four v hv n k2 k3,column_four,
    value1_binding v (v^n) ((v^k2)^2) ((v^k3)^2),
    value2_binding v (v^n) ((v^k2)^2) ((v^k3)^2)]
  have h := PhysicalSecondLocal04Assembly811.literal_coefficient_at v hv n k2 k3 hk
  simp only [originalSignedTerms, originalNode5, originalNode8, originalNode2,
    originalNode3, originalNode4, originalNode6, originalNode7,
    p1, div_self one_ne_zero, mul_one, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero] at h
  linear_combination -h

theorem column_5_alias (v N Y Z : K) :
    PhysicalSecondScalarAssembly811.momentRow v N Y (PhysicalSecondQuotientRow811.row v N Z) 5 =
      PhysicalSecondScalarAssembly811.momentRow v N Y (PhysicalSecondQuotientRow811.row v N Z) 4 := by
  unfold PhysicalSecondScalarAssembly811.momentRow
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [PhysicalSecondQuotientRow811.row, ThirdSourceMoments811.selectedMatrix130,
    ThirdSourceMoments811.momentCoordinates, ThirdSourceMoments811.originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp

theorem column_20_alias (v N Y Z : K) :
    PhysicalSecondScalarAssembly811.momentRow v N Y (PhysicalSecondQuotientRow811.row v N Z) 20 =
      PhysicalSecondScalarAssembly811.momentRow v N Y (PhysicalSecondQuotientRow811.row v N Z) 4 := by
  unfold PhysicalSecondScalarAssembly811.momentRow
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [PhysicalSecondQuotientRow811.row, ThirdSourceMoments811.selectedMatrix130,
    ThirdSourceMoments811.momentCoordinates, ThirdSourceMoments811.originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp

theorem column_21_alias (v N Y Z : K) :
    PhysicalSecondScalarAssembly811.momentRow v N Y (PhysicalSecondQuotientRow811.row v N Z) 21 =
      PhysicalSecondScalarAssembly811.momentRow v N Y (PhysicalSecondQuotientRow811.row v N Z) 4 := by
  unfold PhysicalSecondScalarAssembly811.momentRow
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [PhysicalSecondQuotientRow811.row, ThirdSourceMoments811.selectedMatrix130,
    ThirdSourceMoments811.momentCoordinates, ThirdSourceMoments811.originalKeep130,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  simp

def Class04 (j : Fin 44) : Prop := j=4 ∨ j=5 ∨ j=20 ∨ j=21

theorem flux_zero (v N Y Z : K) (j : Fin 44) (hj : Class04 j) :
    PhysicalSecondPrimitiveData811.originalPrimitiveRow v N Y Z j = 0 := by
  rcases hj with rfl | rfl | rfl | rfl <;> rfl

theorem selected_zero (v N Y Z : K) (i : Fin 32) (j : Fin 44) (hj : Class04 j) :
    PhysicalSecondSelectedM811.Assembly.selectedMatrix v N Y Z i j = 0 := by
  rcases hj with rfl | rfl | rfl | rfl <;> fin_cases i <;> rfl

theorem actual_local_balance [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n)
    (j : Fin 44) (hj : Class04 j) :
    PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) j =
      PhysicalSecondScalarAssembly811.momentRow v (v^n) ((v^k2)^2)
        (PhysicalSecondQuotientRow811.row v (v^n) ((v^k3)^2)) j +
      (Matrix.vecMul (PhysicalSecondPrimitiveData811.originalPrimitiveRow v (v^n) ((v^(k2+1))^2) ((v^k3)^2))
        (SecondSourceAssembly811.serializedMatrix v n k2 k3)) j -
      PhysicalSecondPrimitiveData811.originalPrimitiveRow v (v^n) ((v^k2)^2) ((v^k3)^2) j := by
  rw [PhysicalSecondFluxZeroClasses811.actual_selected_contraction v n k2 k3 hk j,
    flux_zero v (v^n) ((v^k2)^2) ((v^k3)^2) j hj]
  simp_rw [selected_zero v (v^n) ((v^k2)^2) ((v^k3)^2) _ j hj, mul_zero,
    Finset.sum_const_zero, add_zero, sub_zero]
  have h := actual_four_moment v hv n k2 k3 hk
  rcases hj with rfl | rfl | rfl | rfl
  · exact h
  · rw [column_5_alias]; exact h
  · rw [column_20_alias]; exact h
  · rw [column_21_alias]; exact h

#print axioms flux_zero
#print axioms selected_zero
#print axioms actual_local_balance
#print axioms column_four
#print axioms actual_four_moment
#print axioms compact_four
#print axioms actual_input_four
#print axioms value1_binding
#print axioms value2_binding
end JonesRec.Holonomic.PhysicalSecondClass04Binding811
