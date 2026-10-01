import JonesRec.Holonomic.ExternalVariable
import JonesRec.Ore.BoundedClearedRelations

/-! Actual k-free relation existence for reciprocal-factorial products.
The source determines a finite rectangular coefficient space. Support and
degree bounds are proved from its affine slopes, not supplied by a caller. -/
namespace JonesRec.Holonomic.ReciprocalProduct
open MvPolynomial
variable {K α : Type*} [Field K] {r : ℕ}

def slopeComplexity (I : Finset α) (a : α → AffineIndex r) : ℕ :=
  ∑ t ∈ I, 2 * (∑ j, ((a t).coeff j).natAbs) ^ 2

theorem numerator_degree_uniform (v : K) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ))
    (H : ℕ) (hH : ∀ j, bound j ≤ H) (j : Fin r) :
    (numerator v I a bound s).degreeOf j ≤ slopeComplexity I a * H := by
  apply (numerator_degree_linear v I a bound s hs j).trans
  rw [slopeComplexity, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t ht
  have hw : (∑ l, ((a t).coeff l).natAbs * bound l) ≤
      (∑ l, ((a t).coeff l).natAbs) * H := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun l _ => Nat.mul_le_mul_left _ (hH l))
  have hj : ((a t).coeff j).natAbs ≤ ∑ l, ((a t).coeff l).natAbs :=
    Finset.single_le_sum (f := fun l => ((a t).coeff l).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  calc
    _ ≤ ((∑ l, ((a t).coeff l).natAbs) * H) *
        (2 * (∑ l, ((a t).coeff l).natAbs)) :=
      Nat.mul_le_mul hw (Nat.mul_le_mul_left 2 hj)
    _ = _ := by ring

def relationExternalCount (I : Finset α) (a : α → AffineIndex (r+1)) : ℕ :=
  externalCount r (slopeComplexity I a)

def relationInternalCount (I : Finset α) (a : α → AffineIndex (r+1)) : ℕ :=
  internalCount r (slopeComplexity I a) (slopeComplexity I a) 0

abbrev ShiftLabels (I : Finset α) (a : α → AffineIndex (r+1)) :=
  Fin (relationExternalCount I a) × (Fin r → Fin (relationInternalCount I a))

def relationBox (I : Finset α) (a : α → AffineIndex (r+1)) : Fin (r+1) → ℕ :=
  Fin.cons (relationExternalCount I a) (fun _ => relationInternalCount I a)

def relationShift (I : Finset α) (a : α → AffineIndex (r+1)) (i : ShiftLabels I a) : Index (r+1) :=
  Fin.cons (i.1.val : ℤ) (fun j => ((i.2 j).val : ℤ))

theorem relationShift_mem_box (I : Finset α) (a : α → AffineIndex (r+1))
    (i : ShiftLabels I a) : ∀ j,
    0 ≤ relationShift I a i j ∧ relationShift I a i j ≤ (relationBox I a j : ℤ) := by
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [relationShift, relationBox, Fin.cons_zero]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.le_of_lt i.1.isLt⟩
  · simp only [relationShift, relationBox, Fin.cons_succ]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.le_of_lt (i.2 j).isLt⟩

noncomputable def internalNumerator (v : K) (I : Finset α) (a : α → AffineIndex (r+1))
    (i : ShiftLabels I a) : MvPolynomial (Fin r) (Polynomial K) :=
  ExternalVariable.split (numerator v I a (relationBox I a) (relationShift I a i))

theorem relationNumerator_degree (v : K) (I : Finset α) (a : α → AffineIndex (r+1))
    (i : ShiftLabels I a) (j : Fin (r+1)) :
    (numerator v I a (relationBox I a) (relationShift I a i)).degreeOf j ≤
      slopeComplexity I a * relationExternalCount I a +
        slopeComplexity I a * relationInternalCount I a := by
  rw [← Nat.mul_add]
  apply numerator_degree_uniform v I a _ _ (relationShift_mem_box I a i)
  intro j
  refine Fin.cases ?_ (fun _ => ?_) j
  · simp [relationBox]
  · simp [relationBox]

/-- Nonzero polynomial coefficients exist in the explicitly computed box.
The fraction field is used only to prove finite-dimensional dependence. The
resulting coefficients remain polynomials, ready for total specialization. -/
theorem exists_polynomial_numerator_relation (v : K) (I : Finset α)
    (a : α → AffineIndex (r+1)) :
    ∃ c : ShiftLabels I a → Polynomial K, (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤
        (relationExternalCount I a * relationInternalCount I a ^ r) *
          (slopeComplexity I a * relationExternalCount I a +
            slopeComplexity I a * relationInternalCount I a)) ∧
      ∑ i, c i • internalNumerator v I a i = 0 := by
  apply JonesRec.Ore.exists_bounded_rectangular_relation
    (algebraMap (Polynomial K) (RatFunc K)) (RatFunc.algebraMap_injective K)
    r (slopeComplexity I a) (slopeComplexity I a) 0
    (slopeComplexity I a * relationExternalCount I a +
      slopeComplexity I a * relationInternalCount I a)
    (internalNumerator v I a)
  · intro i e he j
    have h1 := MvPolynomial.le_degreeOf_of_mem_support j he
    have h2 := ExternalVariable.split_degree
      (numerator v I a (relationBox I a) (relationShift I a i)) j
    have h3 := relationNumerator_degree v I a i j.succ
    exact (h1.trans h2).trans (by simpa [relationExternalCount, relationInternalCount] using h3)
  · intro i e
    exact (ExternalVariable.split_coeff_degree
      (numerator v I a (relationBox I a) (relationShift I a i)) e).trans
      (relationNumerator_degree v I a i 0)

/-- A genuine nonzero k-free relation for the source: the coefficients depend
only on the external coordinate. No source support bound or successful search
is a premise; the relation follows from the proved affine numerator budget. -/
theorem exists_kFree_relation (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (I : Finset α) (a : α → AffineIndex (r+1)) :
    ∃ c : ShiftLabels I a → Polynomial K, (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤
        (relationExternalCount I a * relationInternalCount I a ^ r) *
          (slopeComplexity I a * relationExternalCount I a +
            slopeComplexity I a * relationInternalCount I a)) ∧
      ∀ n : Index (r+1), ∑ i,
        (c i).eval (v ^ (n 0)) * source v I a (n + relationShift I a i) = 0 := by
  classical
  obtain ⟨c, hc, hb, hp⟩ := exists_polynomial_numerator_relation v I a
  refine ⟨c, hc, hb, ?_⟩
  intro n
  have hh := congrArg ExternalVariable.unsplit hp
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
    ExternalVariable.unsplit_C, internalNumerator, ExternalVariable.unsplit_split, map_zero] at hh
  have h := source_polynomial_relation Finset.univ v hv hd hq I a (relationBox I a)
    (relationShift I a) (fun i => ExternalVariable.external (c i))
    (fun i _ => relationShift_mem_box I a i) hh n
  simpa only [ExternalVariable.eval_external] using h

end JonesRec.Holonomic.ReciprocalProduct
