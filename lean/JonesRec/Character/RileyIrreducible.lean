import JonesRec.Character.RileyRepresentation

/-!
# Riley roots have no common invariant line

Over a field, a line invariant under both meridians has a nonzero common
eigenvector. The elementary statement below actually holds over any integral
domain, without algebraic closure or characteristic restrictions.
-/

namespace JonesRec.Character.Riley

theorem upper_eigenvector {K : Type*} [CommRing K] [IsDomain K]
    (v : Fin 2 → K) (a : K) (h : (upper 1).mulVec v = a • v) : v 1 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [upper, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hz : (a-1) * v 1 = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp hz with ha | hv
  · have ha1 : a = 1 := sub_eq_zero.mp ha
    simpa [ha1] using h0
  · exact hv

theorem no_common_eigenvector {K : Type*} [CommRing K] [IsDomain K]
    (u : K) (hu : u ≠ 0) (v : Fin 2 → K) (a b : K)
    (hx : (upper 1).mulVec v = a • v)
    (hy : (lower u 1).mulVec v = b • v) : v = 0 := by
  have hv1 := upper_eigenvector v a hx
  have h0 := congrFun hy 1
  simp [lower, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1] at h0
  have hv0 : v 0 = 0 := h0.resolve_left hu
  ext i
  fin_cases i <;> assumption

theorem root_no_common_eigenvector {K : Type*} [CommRing K] [IsDomain K]
    (u : K) (p q : ℕ) (hu : (polynomial p q).eval₂ (Int.castRingHom K) u = 0)
    (v : Fin 2 → K) (a b : K)
    (hx : (upper 1).mulVec v = a • v)
    (hy : (lower u 1).mulVec v = b • v) : v = 0 :=
  no_common_eigenvector u (root_ne_zero p q u hu) v a b hx hy

/-- A root is a unit even when the coefficient ring is not a field. -/
theorem root_isUnit {R : Type*} [CommRing R] (p q : ℕ) (u : R)
    (hu : (polynomial p q).eval₂ (Int.castRingHom R) u = 0) : IsUnit u := by
  have h := congrArg (Polynomial.eval₂ (Int.castRingHom R) u)
    (Polynomial.X_mul_divX_add (polynomial p q))
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C, polynomial_constant, map_one, hu] at h
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-((polynomial p q).divX.eval₂ (Int.castRingHom R) u), ?_⟩
  linear_combination -h

/-- The trace of the product recovers the parameter. -/
theorem trace_meridians {R : Type*} [CommRing R] (u : R) :
    Matrix.trace (upper 1 * lower u 1) = 2-u := by
  simp [upper, lower, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Distinct parameters cannot give conjugate marked meridian pairs. -/
theorem parameter_eq_of_conjugate {R : Type*} [CommRing R] (u v : R) (A : (Mat R)ˣ)
    (hx : (A : Mat R) * upper 1 * (↑A⁻¹ : Mat R) = upper 1)
    (hy : (A : Mat R) * lower u 1 * (↑A⁻¹ : Mat R) = lower v 1) : u = v := by
  have h : (A : Mat R) * (upper 1 * lower u 1) * (↑A⁻¹ : Mat R) =
      upper 1 * lower v 1 := by
    calc
      _ = ((A : Mat R) * upper 1 * (↑A⁻¹ : Mat R)) *
          ((A : Mat R) * lower u 1 * (↑A⁻¹ : Mat R)) := by simp [mul_assoc]
      _ = _ := by rw [hx, hy]
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_units_conj, trace_meridians, trace_meridians] at ht
  exact sub_right_injective ht

end JonesRec.Character.Riley

#print axioms JonesRec.Character.Riley.root_no_common_eigenvector

#print axioms JonesRec.Character.Riley.root_isUnit
#print axioms JonesRec.Character.Riley.parameter_eq_of_conjugate
