import JonesRec.Holonomic.BoxRelationCompiler
import JonesRec.Holonomic.PhaseReciprocalProduct
import JonesRec.Holonomic.ReciprocalRelation

/-! Computed k-free relations for quadratic phases times reciprocal-factorial
products. Both the shift box and its coefficient space follow from the source. -/
namespace JonesRec.Holonomic.PhaseReciprocalProduct
open MvPolynomial
variable {K α : Type*} [Field K] {r : ℕ}

def phaseComplexity (g : QuadraticIndex r) : ℕ :=
  2 * ∑ i, ∑ j, (g.matrix i j + g.matrix j i).natAbs

def complexity (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r) : ℕ :=
  phaseComplexity g + ReciprocalProduct.slopeComplexity I a

theorem shiftBudget_uniform (g : QuadraticIndex r) (bound : Fin r → ℕ)
    (H : ℕ) (hH : ∀ j, bound j ≤ H) (j : Fin r) :
    2 * g.shiftBudget bound j ≤ phaseComplexity g * H := by
  have hrow : (∑ l, (g.matrix j l + g.matrix l j).natAbs) ≤
      ∑ i, ∑ l, (g.matrix i l + g.matrix l i).natAbs :=
    Finset.single_le_sum (f := fun i => ∑ l, (g.matrix i l + g.matrix l i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hw : g.shiftBudget bound j ≤
      (∑ l, (g.matrix j l + g.matrix l j).natAbs) * H := by
    rw [QuadraticIndex.shiftBudget, Finset.sum_mul]
    exact Finset.sum_le_sum (fun l _ => Nat.mul_le_mul_left _ (hH l))
  calc
    _ ≤ 2 * ((∑ l, (g.matrix j l + g.matrix l j).natAbs) * H) :=
      Nat.mul_le_mul_left 2 hw
    _ ≤ 2 * ((∑ i, ∑ l, (g.matrix i l + g.matrix l i).natAbs) * H) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right H hrow)
    _ = _ := by simp [phaseComplexity, mul_assoc]

theorem numerator_degree_uniform (v : K) (g : QuadraticIndex r)
    (I : Finset α) (a : α → AffineIndex r) (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ))
    (H : ℕ) (hH : ∀ j, bound j ≤ H) (j : Fin r) :
    (numerator v g I a bound s).degreeOf j ≤ complexity g I a * H := by
  unfold numerator
  apply (degreeOf_mul_le j _ _).trans
  rw [complexity, add_mul]
  exact Nat.add_le_add
    ((g.shiftBox_numerator_degree v bound s hs j).trans (shiftBudget_uniform g bound H hH j))
    (ReciprocalProduct.numerator_degree_uniform v I a bound s hs H hH j)

/-- All hypotheses concern the scalar and the explicit factorial interpreter.
There is no annihilator, successful search, or degree-bound input. -/
theorem exists_kFree_relation (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (g : QuadraticIndex (r+1)) (I : Finset α) (a : α → AffineIndex (r+1)) :
    ∃ c : BoxRelationCompiler.Labels r (complexity g I a) 0 → Polynomial K,
      (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤
        (BoxRelationCompiler.externalSize r (complexity g I a) *
          BoxRelationCompiler.internalSize r (complexity g I a) 0 ^ r) *
            BoxRelationCompiler.budget r (complexity g I a) 0) ∧
      ∀ n : Index (r+1), ∑ i, (c i).eval (v ^ (n 0)) *
        source v g I a (n + BoxRelationCompiler.shift r (complexity g I a) 0 i) = 0 := by
  apply BoxRelationCompiler.exists_kFree_relation v (source v g I a)
    (complexity g I a) 0 (numerator v g I a) (envelope v g I a) (clearing v g I a)
  · exact clearing_ne_zero v hv hd g I a
  · exact numerator_source v hv hd hq g I a
  · intro bound s hs H hH j
    simpa using numerator_degree_uniform v g I a bound s hs H hH j

end JonesRec.Holonomic.PhaseReciprocalProduct

#print axioms JonesRec.Holonomic.BoxRelationCompiler.exists_kFree_relation
#print axioms JonesRec.Holonomic.PhaseReciprocalProduct.exists_kFree_relation
