import Mathlib

/-!
# The field-degree contribution to characteristic multiplicity

For a finite field extension E/K and x in E, multiplication by x has
characteristic polynomial minpoly(x) raised to [E : K(x)]. This formalizes
the field part of MULTIPLICITY_PLAN.md; primary thickenings and the knot
module identification remain separate obligations.
-/

namespace JonesRec.Character

open Polynomial Module
open scoped IntermediateField

theorem charpoly_blockDiagonal {K : Type*} [CommRing K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : κ → Matrix ι ι K) :
    (Matrix.blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  have h : Matrix.charmatrix (Matrix.blockDiagonal M) =
      Matrix.blockDiagonal (fun k => Matrix.charmatrix (M k)) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases hkl : k = l
    · subst l
      simp [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply,
        Matrix.diagonal_apply]
    · simp [Matrix.blockDiagonal_apply, hkl]
  simp only [Matrix.charpoly, h, Matrix.det_blockDiagonal]

theorem multiplication_charpoly {K E : Type*} [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] (x : E) :
    (Algebra.lmul K E x).charpoly = (minpoly K x) ^ finrank K⟮x⟯ E := by
  classical
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hx
  let b := Module.finBasis K⟮x⟯ E
  have hgen : algebraMap K⟮x⟯ E pb.gen = x := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen]
  rw [← LinearMap.charpoly_toMatrix _ (pb.basis.smulTower b)]
  change (Algebra.leftMulMatrix (pb.basis.smulTower b) x).charpoly = _
  have hm := Algebra.smulTower_leftMulMatrix_algebraMap pb.basis b pb.gen
  rw [hgen] at hm
  rw [hm, charpoly_blockDiagonal]
  simp only [charpoly_leftMulMatrix]
  simp [pb, IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]

end JonesRec.Character

#print axioms JonesRec.Character.multiplication_charpoly
