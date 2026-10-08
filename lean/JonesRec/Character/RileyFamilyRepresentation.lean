import JonesRec.Character.RileyRepresentation

/-!
# Actual representations in the eigenvalue family

The eigenvalue is a unit of the coefficient ring. The scalar equation is
the family equation, and the resulting map takes values in `SL(2,R)`.
-/

namespace JonesRec.Character.Riley

open Presentations

def upperDiagonalSL {R : Type*} [CommRing R] (s : Rˣ) : SL2 R :=
  ⟨upperDiagonal (s : R) (↑s⁻¹), by simp [upperDiagonal, Matrix.det_fin_two]⟩

def lowerDiagonalSL {R : Type*} [CommRing R] (s : Rˣ) (u : R) : SL2 R :=
  ⟨lowerDiagonal (s : R) (↑s⁻¹) u, by simp [lowerDiagonal, Matrix.det_fin_two]⟩

theorem signed_diagonal_wordValue_matrix {R : Type*} [CommRing R] (s : Rˣ) (u : R)
    (w : List (Bool × ℤ)) (hw : ∀ a ∈ w, a.2 = 1 ∨ a.2 = -1) :
    ((wordValue (upperDiagonalSL s) (lowerDiagonalSL s u) w : SL2 R) : Mat R) =
      diagonalWord (s : R) (↑s⁻¹) u w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have he := hw a (by simp)
    have ht := ih (fun e h => hw e (by simp [h]))
    simp only [wordValue, List.map_cons, List.prod_cons,
      Matrix.SpecialLinearGroup.coe_mul] at ht ⊢
    rw [ht]
    simp only [diagonalWord, List.map_cons, List.prod_cons]
    congr 1
    rcases a with ⟨b,e⟩
    rcases he with rfl | rfl <;> cases b <;>
      simp [diagonalLetter, upperDiagonalSL, lowerDiagonalSL,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
        upperDiagonal, lowerDiagonal]

def familyEquation {R : Type*} [CommRing R] (s : Rˣ) (u : R) (p q : ℕ) : R :=
  diagonalWord (s : R) (↑s⁻¹) u (schubertWord p q) 0 0 +
    ((↑s⁻¹ : R) - s) * diagonalWord (s : R) (↑s⁻¹) u (schubertWord p q) 0 1

theorem family_root_relation {R : Type*} [CommRing R] (s : Rˣ) (u : R) {p q : ℕ}
    (h : ValidSchubert p q) (hf : familyEquation s u p q = 0) :
    wordValue (upperDiagonalSL s) (lowerDiagonalSL s u) (schubertWord p q) * upperDiagonalSL s =
      lowerDiagonalSL s u * wordValue (upperDiagonalSL s) (lowerDiagonalSL s u) (schubertWord p q) := by
  apply Subtype.ext
  change ((wordValue (upperDiagonalSL s) (lowerDiagonalSL s u) (schubertWord p q) : SL2 R) : Mat R) *
      upperDiagonal (s : R) (↑s⁻¹) = lowerDiagonal (s : R) (↑s⁻¹) u *
      ((wordValue (upperDiagonalSL s) (lowerDiagonalSL s u) (schubertWord p q) : SL2 R) : Mat R)
  rw [signed_diagonal_wordValue_matrix s u _ (schubert_signed p q), diagonal_relation_iff]
  exact ⟨hf, diagonal_symmetry_of_mirror _ _ _ _ (schubertWord_mirror h)⟩

def familyRepresentation {R : Type*} [CommRing R] (s : Rˣ) (u : R) {p q : ℕ}
    (h : ValidSchubert p q) (hf : familyEquation s u p q = 0) :
    SchubertGroup p q →* SL2 R :=
  schubertHom p q (upperDiagonalSL s) (lowerDiagonalSL s u) (family_root_relation s u h hf)

theorem familyEquation_one {R : Type*} [CommRing R] (u : R) (p q : ℕ) :
    familyEquation (1 : Rˣ) u p q = (polynomial p q).eval₂ (Int.castRingHom R) u := by
  simp [familyEquation, diagonalWord_one, polynomial_eval₂]

end JonesRec.Character.Riley

#print axioms JonesRec.Character.Riley.familyRepresentation
#print axioms JonesRec.Character.Riley.familyEquation_one
