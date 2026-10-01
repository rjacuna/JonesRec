import JonesRec.Holonomic.ReciprocalResidualMatrix

namespace JonesRec.Holonomic.ReciprocalProduct
open Polynomial
noncomputable section
variable {K α : Type*} [Field K] {r d : ℕ}

def operatorResidual (f : ℚ →+* K) (v : K) (g : Fin (d+1) → ℚ[X][X])
    (F : ℕ → K) (n : ℕ) : K :=
  ∑ h, coefficientEval f v (n : ℤ) (g h) * F (n+h.val)

def residualSource (f : ℚ →+* K) (v : K) (I : Finset α)
    (a : α → AffineIndex (r+1)) (g : Fin (d+1) → ℚ[X][X]) (n : Index (r+1)) : K :=
  ∑ h, coefficientEval f v (n 0) (g h) *
    source v I a (n+Fin.cons (h.val : ℤ) (fun _ => 0))

lemma residualSource_shift (f : ℚ →+* K) (v : K) (hv : v ≠ 0)
    (I : Finset α) (a : α → AffineIndex (r+1)) (g : Fin (d+1) → ℚ[X][X])
    (n : Index (r+1)) (i : ResidualLabels I a d) :
    residualSource f v I a g (n+BoxRelationCompiler.shift r (slopeComplexity I a) (slopeComplexity I a*d) i) =
      ∑ h, coefficientEval f v (n 0) (JonesRec.Ore.polynomialQShift i.1.val (g h)) *
        source v I a (n+residualShift I a i h) := by
  apply Finset.sum_congr rfl
  intro h hh
  rw [JonesRec.Ore.polynomialQShift_eval f v hv]
  congr 2
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [BoxRelationCompiler.shift,residualShift,add_assoc]

lemma residualColumn_source (f : ℚ →+* K) (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (I : Finset α) (a : α → AffineIndex (r+1)) (g : Fin (d+1) → ℚ[X][X])
    (n : Index (r+1)) (i : ResidualLabels I a d) :
    v^(-baseRadius I a (residualBox I a d)) * matrixEval f v n (residualColumn I a g i) *
      envelope v I a (residualBox I a d) n =
    clearing v I a (residualBox I a d) n *
      residualSource f v I a g (n+BoxRelationCompiler.shift r (slopeComplexity I a) (slopeComplexity I a*d) i) := by
  rw [residualSource_shift f v hv]
  simp only [residualColumn,map_sum,map_mul,matrixEval_coefficient,
    matrixEval_map_rationalSplit,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h hh
  have hnum := basePolynomial_eval v hv I a (residualBox I a d) (residualShift I a i h)
    (residualShift_mem_box I a i h) n
  have hsource := numerator_source v hv hd hq I a (residualBox I a d) n
    (residualShift I a i h) (residualShift_mem_box I a i h)
  rw [hnum] at hsource
  calc
    _ = coefficientEval f v (n 0) (JonesRec.Ore.polynomialQShift i.1.val (g h)) *
        (v^(-baseRadius I a (residualBox I a d)) *
          sourcePolynomialEval v n (basePolynomial I a (residualBox I a d) (residualShift I a i h)) *
            envelope v I a (residualBox I a d) n) := by ring
    _ = _ := by rw [hsource]; ring

theorem exists_bounded_residual_source_relation
    (f : ℚ →+* K) (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (I : Finset α) (a : α → AffineIndex (r+1)) (g : Fin (d+1) → ℚ[X][X]) :
    ∃ c : ResidualLabels I a d → ℚ[X][X], (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ residualRelationBound I a g) ∧
      ∀ n : Index (r+1), ∑ i, coefficientEval f v (n 0) (c i) *
        residualSource f v I a g
          (n+BoxRelationCompiler.shift r (slopeComplexity I a) (slopeComplexity I a*d) i) = 0 := by
  classical
  obtain ⟨c,hc,hb,hrel⟩ := exists_bounded_residual_matrix_relation I a g
  refine ⟨c,hc,hb,?_⟩
  intro n
  have hm := congrArg (matrixEval f v n) hrel
  simp only [map_sum,map_mul,map_zero,matrixEval_coefficient] at hm
  have hz := congrArg (fun z : K => v^(-baseRadius I a (residualBox I a d))*z*
    envelope v I a (residualBox I a d) n) hm
  simp only [Finset.mul_sum,Finset.sum_mul,mul_zero,zero_mul] at hz
  have hc0 : clearing v I a (residualBox I a d) n *
      (∑ i, coefficientEval f v (n 0) (c i) * residualSource f v I a g
        (n+BoxRelationCompiler.shift r (slopeComplexity I a) (slopeComplexity I a*d) i)) = 0 := by
    rw [Finset.mul_sum]
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_left_comm, mul_assoc, ← residualColumn_source f v hv hd hq I a g n i]
    ring
  exact (mul_eq_zero.mp hc0).resolve_left (clearing_ne_zero v hv hd I a _ n)

end
end JonesRec.Holonomic.ReciprocalProduct
