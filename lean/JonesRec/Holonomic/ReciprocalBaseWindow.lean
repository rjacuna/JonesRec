import JonesRec.Holonomic.ReciprocalBaseSemantics
import JonesRec.Holonomic.MultiShiftGenerating
import JonesRec.Holonomic.ReciprocalMultisum
import JonesRec.Holonomic.HabiroKernel
import JonesRec.Ore.Germ

/-! Presentation-derived finite zero windows for reciprocal-factorial multisums.
The base-degree budget comes from the symbolic source, not an input recurrence. -/
namespace JonesRec.Holonomic.ReciprocalProduct
open Polynomial
noncomputable section
variable {K α : Type*} [Field K] {r : ℕ}

theorem exists_bounded_base_multisum_recurrence
    (f : ℚ →+* K) (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (I : Finset α) (a : α → AffineIndex (r+1))
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => source v I a (Fin.cons (n : ℤ) k))) :
    ∃ b : Fin (relationExternalCount I a) → ℚ[X][X],
      (∃ j, b j ≠ 0) ∧
      (∀ j, (b j).natDegree ≤ baseRelationBound I a) ∧
      ∀ n : ℕ, ∑ j, coefficientEval f v (n : ℤ) (b j) * multisum v I a (n+j.val) = 0 := by
  classical
  obtain ⟨c,hc,hb,hlocal⟩ := exists_bounded_base_kFree_relation f v hv hd hq I a
  let shift : (Fin r → Fin (relationInternalCount I a)) → Index r :=
    fun l j => ((l j).val : ℤ)
  have hinj : Function.Injective shift := by
    intro l m h
    funext j
    apply Fin.ext
    have he : ((l j).val : ℤ) = ((m j).val : ℤ) := congrFun h j
    exact_mod_cast he
  have hsplit : ∀ (n : ℕ) (k : Index r) (j : Fin (relationExternalCount I a))
      (l : Fin r → Fin (relationInternalCount I a)),
      Fin.cons (n : ℤ) k + relationShift I a (j,l) =
        Fin.cons ((n+j.val : ℕ) : ℤ) (k + shift l) := by
    intro n k j l
    funext z
    refine Fin.cases ?_ (fun z => ?_) z
    · simp [relationShift]
    · simp [relationShift, shift]
  obtain ⟨b,hn,hdegree,hsum⟩ := exists_summed_relation_of_lattice_source r
    (fun n : ℕ => coefficientEval f v (n : ℤ)) shift hinj
    (fun j l => c (j,l)) (JonesRec.Ore.degreeBand ℚ[X] (baseRelationBound I a))
    (fun j l => hb (j,l))
    (fun n j k => source v I a (Fin.cons ((n+j.val : ℕ) : ℤ) k))
    (fun n j => hfinite (n+j.val))
    (by obtain ⟨⟨j,l⟩,h⟩ := hc; exact ⟨j,l,h⟩)
    (by intro n k; simpa [Fintype.sum_prod_type, hsplit] using hlocal (Fin.cons (n : ℤ) k))
  exact ⟨b,hn,hdegree,hsum⟩

lemma coefficientEval_X (n : ℕ) :
    coefficientEval RatFunc.C (RatFunc.X : RatFunc ℚ) (n : ℤ) =
      JonesRec.Ore.specializeQRat n := by
  apply Polynomial.ringHom_ext
  · intro p
    have h : Polynomial.eval₂RingHom RatFunc.C ((RatFunc.X : RatFunc ℚ)^n) =
        (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.eval₂RingHom Polynomial.C (X^n)) := by
      apply Polynomial.ringHom_ext <;> simp
    simpa [coefficientEval, JonesRec.Ore.specializeQRat, JonesRec.Ore.specializeQ] using
      DFunLike.congr_fun h p
  · simp [coefficientEval, JonesRec.Ore.specializeQRat, JonesRec.Ore.specializeQ]

/-- Presentation-derived polynomial recurrence bounds at the symbolic base
parameter. Scalar genericity is discharged internally. The order budget uses
J, a safe bound on the J available external shifts. -/
theorem symbolic_multisum_bounds (I : Finset α) (a : α → AffineIndex (r+1))
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => source (RatFunc.X : RatFunc ℚ) I a (Fin.cons (n : ℤ) k))) :
    JonesRec.Ore.HasPolynomialRecurrenceBounds
      (multisum (RatFunc.X : RatFunc ℚ) I a) 0
      (baseRelationBound I a) (relationExternalCount I a) := by
  classical
  letI : JonesRec.Ore.QGeneric ((RatFunc.X : RatFunc ℚ)^2) := by
    constructor
    · exact pow_ne_zero _ RatFunc.X_ne_zero
    · intro m hm he
      exact JonesRec.Ore.QGeneric.pow_ne_one (q := (RatFunc.X : RatFunc ℚ))
        (2*m) (by omega) (by simpa only [pow_mul] using he)
  obtain ⟨b,hb,hd,hr⟩ := exists_bounded_base_multisum_recurrence RatFunc.C
    (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
    (HabiroKernel.quantum_unit_ne_zero _) (HabiroKernel.qn_int_succ_ne_zero _) I a hfinite
  let J := relationExternalCount I a
  let c : ℕ → ℚ[X][X] := fun j => if h : j < J then b ⟨j,h⟩ else 0
  apply JonesRec.Ore.polynomialBounds_of_nonzero_bounded_family _ 0 _ J c
  · obtain ⟨j,hj⟩ := hb
    exact ⟨j.val, Nat.le_of_lt j.isLt, by simpa [c, J, j.isLt] using hj⟩
  · intro j hj
    dsimp [c]
    split_ifs with h
    · exact hd ⟨j,h⟩
    · simp
  · intro n hn
    rw [Finset.sum_range_succ]
    have hcJ : c J = 0 := by simp [c]
    rw [hcJ, map_zero, zero_mul, add_zero]
    rw [← Fin.sum_univ_eq_sum_range]
    have h := hr n
    rw [coefficientEval_X] at h
    simpa [c] using h

/-- A finite zero test derived from the source presentation itself. There is
no recurrence or residual-annihilation premise. This theorem is for the
reciprocal-factorial source class with actual finite slices. -/
theorem zero_of_presentation_windows (I : Finset α) (a : α → AffineIndex (r+1))
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => source (RatFunc.X : RatFunc ℚ) I a (Fin.cons (n : ℤ) k)))
    (hw : ∀ n < baseRelationBound I a + 1 + relationExternalCount I a,
      multisum (RatFunc.X : RatFunc ℚ) I a n = 0) :
    ∀ n, multisum (RatFunc.X : RatFunc ℚ) I a n = 0 := by
  apply JonesRec.Ore.zero_of_polynomial_recurrence_bounds (symbolic_multisum_bounds I a hfinite)
  simpa using hw

end
end JonesRec.Holonomic.ReciprocalProduct
