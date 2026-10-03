import JonesRec.Skein.BoundaryDAGActual
import JonesRec.Skein.BoundaryExpression
import JonesRec.Skein.K811BoundaryWord

/-! The corrected stored eight-letter word as a compositional,
noncommutative expression certificate. Only letters 2 and -1 occur.
This transports actual local maps; it does not identify a longitude,
close the vacuum, or assert raw Ahat annihilation. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u v
variable {K : Type u} [Field K]

def boundaryChangedExpr (v m : K) : BoundaryExpr K :=
  .add (.add (.mul (.scalar v) (.mul (.generator 0) (.generator 1)))
    (.mul (.scalar (-(v ^ 2))) (.generator 2))) (.scalar (-(2 * v * m ^ 2)))

def boundaryStoredLocalExpr (v m : K) (l : ℤ) : Fin 3 → BoundaryExpr K :=
  if l = 2 then ![boundaryChangedExpr v m, .generator 1, .generator 0]
  else ![.generator 0, boundaryChangedExpr v m, .generator 1]

noncomputable def boundaryStoredCross {R : Type v} [Ring R] [Algebra K R]
    (C₁ C₂ : R ≃ₐ[K] R) (l : ℤ) : R ≃ₐ[K] R :=
  if l = 2 then C₂ else C₁.symm

theorem boundaryStoredLocalExpr_bound {R : Type v} [Ring R] [Algebra K R]
    (C₁ C₂ : R ≃ₐ[K] R) (X Y : R) (v m : K)
    (h : BoundaryDAGLocalMaps C₁ C₂ X Y v m) (l : ℤ) (hl : l = 2 ∨ l = -1)
    (i : Fin 3) :
    BoundaryExpr.eval ![X,Y,C₁ Y] (boundaryStoredLocalExpr v m l i) =
      boundaryStoredCross C₁ C₂ l (![X,Y,C₁ Y] i) := by
  rcases h with ⟨_, ⟨hXi, hi, hZi⟩, ⟨h₂, hY, hZ⟩, _⟩
  have he : BoundaryExpr.eval ![X,Y,C₁ Y] (boundaryChangedExpr v m) =
      v • (X * Y) - (v ^ 2) • C₁ Y - (2 * v * m ^ 2) • (1 : R) := by
    simp [boundaryChangedExpr, BoundaryExpr.eval, ← Algebra.smul_def,
      Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]
  rcases hl with rfl | rfl
  · fin_cases i <;> simp only [boundaryStoredLocalExpr, boundaryStoredCross,
      if_true, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ']
    · simpa only [he] using h₂.symm
    · change Y = C₂ Y
      exact hY.symm
    · change X = C₂ (C₁ Y)
      exact hZ.symm
  · fin_cases i <;> simp only [boundaryStoredLocalExpr, boundaryStoredCross,
      show (-1 : ℤ) ≠ 2 by decide, if_false,
      Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ']
    · change X = C₁.symm X
      exact hXi.symm
    · simpa only [he] using hi.symm
    · change Y = C₁.symm (C₁ Y)
      exact hZi.symm

/-- Every stored-word root equals the actual iterated conjugation. The
word recursion agrees with the kernel-checked cable convention. -/
theorem boundaryStoredWord_bound {R : Type v} [Ring R] [Algebra K R]
    (C₁ C₂ : R ≃ₐ[K] R) (X Y : R) (v m : K)
    (h : BoundaryDAGLocalMaps C₁ C₂ X Y v m) (i : Fin 3) :
    BoundaryExpr.eval ![X,Y,C₁ Y]
      (BoundaryExpr.physicalWordImage (boundaryStoredLocalExpr v m) K811BoundaryWord.word i) =
      BoundaryExpr.physicalWordEquiv (boundaryStoredCross C₁ C₂) K811BoundaryWord.word
        (![X,Y,C₁ Y] i) := by
  apply BoundaryExpr.physicalWordImage_eq
  intro l hl j
  apply boundaryStoredLocalExpr_bound C₁ C₂ X Y v m h l _ j
  simp [K811BoundaryWord.word] at hl
  omega

#print axioms boundaryStoredWord_bound
end JonesRec.Skein
