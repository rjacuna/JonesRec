import Mathlib

/-!
# Two obstructions to an unrestricted specialization argument

There is no algebra homomorphism from the full rational function field to
its coefficient field. A polynomial matrix family can keep its characteristic
polynomial while its minimal-polynomial degree drops at a regular parameter.
-/

namespace JonesRec.Character.SpecializationExamples
open Polynomial

theorem no_ratfunc_specialization {K : Type*} [Field K]
    (φ : RatFunc K →ₐ[K] K) : False := by
  let a := φ RatFunc.X
  have he : RatFunc.X = algebraMap K (RatFunc K) a := by
    apply φ.injective
    simpa using (φ.commutes a).symm
  have hp : (X : K[X]) = C a := by
    apply RatFunc.algebraMap_injective K
    simpa only [RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using he
  exact X_sub_C_ne_zero a (sub_eq_zero.mpr hp)

def jordan {K : Type*} [Field K] (a t : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a,t;0,a]

theorem jordan_charpoly {K : Type*} [Field K] (a t : K) :
    (jordan a t).charpoly = (X-C a)^2 := by
  rw [Matrix.charpoly_fin_two]
  simp [jordan, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

theorem jordan_nonscalar {K : Type*} [Field K] (a t : K) (ht : t ≠ 0) :
    jordan a t ∉ (algebraMap K (Matrix (Fin 2) (Fin 2) K)).range := by
  rintro ⟨c,hc⟩
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hc
  apply ht
  simpa [jordan, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply] using h.symm

theorem jordan_minpoly {K : Type*} [Field K] (a t : K) (ht : t ≠ 0) :
    minpoly K (jordan a t) = (X-C a)^2 := by
  have hdeg := (minpoly.two_le_natDegree_iff (Matrix.isIntegral (jordan a t))).mpr
    (jordan_nonscalar a t ht)
  have hdvd := Matrix.minpoly_dvd_charpoly (jordan a t)
  rw [jordan_charpoly] at hdvd
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Matrix.isIntegral (jordan a t))) ((monic_X_sub_C a).pow 2) hdvd
  simpa using hdeg

theorem jordan_zero_minpoly {K : Type*} [Field K] (a : K) :
    minpoly K (jordan a 0) = X-C a := by
  have h : jordan a 0 = algebraMap K (Matrix (Fin 2) (Fin 2) K) a := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
  rw [h]
  exact minpoly.eq_X_sub_C _ a

noncomputable def polynomialFamily {K : Type*} [Field K] (a : K) :
    Matrix (Fin 2) (Fin 2) K[X] := !![C a,X;0,C a]

theorem polynomialFamily_eval {K : Type*} [Field K] (a t : K) :
    (polynomialFamily a).map (evalRingHom t) = jordan a t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [polynomialFamily, jordan]

theorem generic_and_special_degrees {K : Type*} [Field K] (a : K) :
    (minpoly (RatFunc K) (jordan (algebraMap K (RatFunc K) a) RatFunc.X)).natDegree = 2 ∧
      (minpoly K (jordan a 0)).natDegree = 1 := by
  rw [jordan_minpoly _ _ RatFunc.X_ne_zero, jordan_zero_minpoly]
  simp

end JonesRec.Character.SpecializationExamples

#print axioms JonesRec.Character.SpecializationExamples.no_ratfunc_specialization
#print axioms JonesRec.Character.SpecializationExamples.generic_and_special_degrees
