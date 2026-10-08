import JonesRec.Character.SeparableCertificate

/-!
# Characteristic multiplicity is not minimal-polynomial multiplicity

On `Q[y]/(y²-2)`, multiplication by `y` has matrix `A` in the basis `(1,y)`.
Multiplication by `y²` is `B = A² = 2I`. Its characteristic polynomial has
a repeated factor, while its minimal polynomial has degree one. No nilpotent
thickening is needed for this phenomenon: the source polynomial is separable.
-/

namespace JonesRec.Character.MultiplicityCounterexample

open Polynomial

abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ
def A : Mat := !![0,2;1,0]
def B : Mat := A * A

theorem B_scalar : B = algebraMap ℚ Mat 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]

theorem source_separable : (X ^ 2 - C (2 : ℚ)).Separable := by
  apply Riley.separable_of_scaled_bezout _ (-2) X 4 (by norm_num)
  norm_num [Polynomial.derivative_pow, map_ofNat, map_neg]
  ring

theorem characteristic : B.charpoly = (X - C (2 : ℚ)) ^ 2 := by
  rw [Matrix.charpoly_fin_two]
  norm_num [B, A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two,
    map_ofNat]
  ring

theorem minimal : minpoly ℚ B = X - C (2 : ℚ) := by
  rw [B_scalar]
  exact minpoly.eq_X_sub_C Mat 2

theorem degrees : B.charpoly.natDegree = 2 ∧ (minpoly ℚ B).natDegree = 1 := by
  rw [characteristic, minimal]
  constructor <;> compute_degree!

end JonesRec.Character.MultiplicityCounterexample

#print axioms JonesRec.Character.MultiplicityCounterexample.degrees
