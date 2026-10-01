import JonesRec.Holonomic.ReciprocalBaseRelation

/-! Exact interpretation of the bounded base-polynomial relation. -/
namespace JonesRec.Holonomic.ReciprocalProduct
open Polynomial MvPolynomial
open scoped LaurentPolynomial
noncomputable section
variable {K α : Type*} [Field K] {r : ℕ}

def coefficientEval (f : ℚ →+* K) (v : K) (n : ℤ) : ℚ[X][X] →+* K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom f (v^n)) v

def matrixEval (f : ℚ →+* K) (v : K) (n : Index (r+1)) :
    Polynomial (MvPolynomial (Fin r) ℚ[X]) →+* K :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom f (v^(n 0))) (fun j => v^(n j.succ))) v

def sourcePolynomialEval (v : K) (n : Index r) :
    Polynomial (BaseCoefficientRing r) →+* K :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (Int.castRingHom K) (fun j => v^(n j))) v

lemma matrixEval_map_rationalSplit (f : ℚ →+* K) (v : K) (n : Index (r+1))
    (p : Polynomial (BaseCoefficientRing (r+1))) :
    matrixEval f v n (p.map rationalSplit) = sourcePolynomialEval v n p := by
  have h : (matrixEval f v n).comp (Polynomial.mapRingHom rationalSplit) =
      sourcePolynomialEval v n := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
        matrixEval, sourcePolynomialEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change MvPolynomial.eval₂Hom _ _ (rationalSplit c) =
        MvPolynomial.eval₂Hom (Int.castRingHom K) (fun j => v^(n j)) c
      have hc : (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom f (v^(n 0)))
          (fun j => v^(n j.succ))).comp rationalSplit =
          MvPolynomial.eval₂Hom (Int.castRingHom K) (fun j => v^(n j)) := by
        apply MvPolynomial.ringHom_ext
        · intro z
          simp [rationalSplit, ExternalVariable.split]
        · intro j
          refine Fin.cases ?_ (fun j => ?_) j <;>
            simp [rationalSplit, ExternalVariable.split]
      exact DFunLike.congr_fun hc c
    · simp [matrixEval, sourcePolynomialEval]
  exact DFunLike.congr_fun h p

lemma matrixEval_coefficient (f : ℚ →+* K) (v : K) (n : Index (r+1))
    (c : ℚ[X][X]) : matrixEval f v n (c.map MvPolynomial.C) = coefficientEval f v (n 0) c := by
  have h : (matrixEval f v n).comp (Polynomial.mapRingHom MvPolynomial.C) =
      coefficientEval f v (n 0) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [matrixEval, coefficientEval]
    · simp [matrixEval, coefficientEval]
  exact DFunLike.congr_fun h c

lemma scalar_specialize (v : K) (hv : v ≠ 0) (n : Index r)
    (p : (BaseCoefficientRing r)[T;T⁻¹]) :
    MvPolynomial.eval (fun j => v^(n j)) (baseSpecialize v hv p) =
      LaurentPolynomial.eval₂
        (MvPolynomial.eval₂Hom (Int.castRingHom K) (fun j => v^(n j))) (Units.mk0 v hv) p := by
  rw [← AddMonoidAlgebra.sum_coeff_single p]
  simp only [Finsupp.sum, map_sum, LaurentPolynomial.single_eq_C_mul_T, map_mul,
    baseSpecialize, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, baseUnit_zpow,
    MvPolynomial.eval_C, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  exact (MvPolynomial.eval₂_eq_eval_map _ _ _).symm

lemma basePolynomial_eval (v : K) (hv : v ≠ 0) (I : Finset α)
    (a : α → AffineIndex r) (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) (n : Index r) :
    MvPolynomial.eval (fun j => v^(n j)) (numerator v I a bound s) =
      v^(-baseRadius I a bound) * sourcePolynomialEval v n (basePolynomial I a bound s) := by
  rw [← baseNumerator_specialize v hv, scalar_specialize,
    basePolynomial_clears I a bound s hs, map_mul, LaurentPolynomial.eval₂_T,
    LaurentPolynomial.eval₂_toLaurent]
  simp [sourcePolynomialEval, Units.val_zpow_eq_zpow_val]

/-- Bounded polynomial minors interpreted on the actual reciprocal-factorial
source. Nonzero coefficients are retained symbolically in ℚ[Q][v], while the
identity is valid under every permitted scalar specialization. -/
theorem exists_bounded_base_kFree_relation
    (f : ℚ →+* K) (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (I : Finset α) (a : α → AffineIndex (r+1)) :
    ∃ c : ShiftLabels I a → ℚ[X][X], (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ baseRelationBound I a) ∧
      ∀ n : Index (r+1), ∑ i, coefficientEval f v (n 0) (c i) *
        source v I a (n+relationShift I a i) = 0 := by
  classical
  obtain ⟨c,hc,hb,hrel⟩ := exists_bounded_base_relation I a
  refine ⟨c,hc,hb,?_⟩
  intro n
  have hm := congrArg (matrixEval f v n) hrel
  simp only [map_sum, map_mul, map_zero, matrixEval_coefficient,
    matrixPolynomial, matrixEval_map_rationalSplit] at hm
  have hp : (∑ i, coefficientEval f v (n 0) (c i) *
      MvPolynomial.eval (fun j => v^(n j))
        (numerator v I a (relationBox I a) (relationShift I a i))) = 0 := by
    simp only [basePolynomial_eval v hv I a _ _ (relationShift_mem_box I a _)]
    have he := congrArg (fun z : K => v^(-baseRadius I a (relationBox I a))*z) hm
    simpa only [Finset.mul_sum, mul_zero, mul_left_comm] using he
  have hz := congrArg (fun z : K => z * envelope v I a (relationBox I a) n) hp
  rw [Finset.sum_mul, zero_mul] at hz
  have hc0 : clearing v I a (relationBox I a) n *
      (∑ i, coefficientEval f v (n 0) (c i) * source v I a (n+relationShift I a i)) = 0 := by
    rw [Finset.mul_sum]
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_assoc, numerator_source v hv hd hq I a _ n _ (relationShift_mem_box I a i)]
    ring
  exact (mul_eq_zero.mp hc0).resolve_left (clearing_ne_zero v hv hd I a _ n)

end
end JonesRec.Holonomic.ReciprocalProduct
