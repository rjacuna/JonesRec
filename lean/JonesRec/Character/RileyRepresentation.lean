import JonesRec.Character.RileySymmetry
import JonesRec.Character.Presentations

/-!
# The representations attached to Riley roots

The codomain is the actual determinant-one matrix group. The source remains
the explicit Schubert presentation; its topological identification is separate.
-/

namespace JonesRec.Character.Riley

open Polynomial Presentations

theorem polynomial_eval₂ {R : Type*} [CommRing R] (p q : ℕ) (u : R) :
    (polynomial p q).eval₂ (Int.castRingHom R) u =
      wordMatrix u (schubertWord p q) 0 0 := by
  simpa [polynomial] using congrArg (fun M : Mat R => M 0 0)
    (wordMatrix_map (Polynomial.eval₂RingHom (Int.castRingHom R) u) X (schubertWord p q))

theorem wordMatrix_zero {R : Type*} [CommRing R] (w : List (Bool × ℤ)) :
    wordMatrix (0 : R) w = upper ((w.map fun a => if a.1 then (a.2 : R) else 0).sum) := by
  induction w with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp [wordMatrix, upper]
  | cons a w ih =>
    simp only [wordMatrix, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    rcases a with ⟨b, e⟩
    cases b <;> simp [letter, lower, upper, add_comm]

theorem polynomial_constant (p q : ℕ) : (polynomial p q).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, polynomial_eval, wordMatrix_zero]
  rfl

theorem root_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (p q : ℕ) (u : R)
    (h : (polynomial p q).eval₂ (Int.castRingHom R) u = 0) : u ≠ 0 := by
  intro hu
  rw [hu, polynomial_eval₂, wordMatrix_zero] at h
  exact one_ne_zero h

abbrev SL2 (R : Type*) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

def upperSL {R : Type*} [CommRing R] (e : R) : SL2 R := ⟨upper e, upper_det e⟩
def lowerSL {R : Type*} [CommRing R] (u e : R) : SL2 R := ⟨lower u e, lower_det u e⟩

theorem signed_wordValue_matrix {R : Type*} [CommRing R] (u : R)
    (w : List (Bool × ℤ)) (hw : ∀ a ∈ w, a.2 = 1 ∨ a.2 = -1) :
    ((wordValue (upperSL (1 : R)) (lowerSL u 1) w : SL2 R) : Mat R) = wordMatrix u w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have he := hw a (by simp)
    have ht := ih (fun e h => hw e (by simp [h]))
    simp only [wordValue, List.map_cons, List.prod_cons,
      Matrix.SpecialLinearGroup.coe_mul] at ht ⊢
    rw [ht]
    simp only [wordMatrix, List.map_cons, List.prod_cons]
    congr 1
    rcases a with ⟨b,e⟩
    rcases he with rfl | rfl <;> cases b <;>
      simp [letter, upperSL, lowerSL, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, upper, lower]

theorem root_relation {R : Type*} [CommRing R] (u : R) {p q : ℕ}
    (h : ValidSchubert p q) (hu : (polynomial p q).eval₂ (Int.castRingHom R) u = 0) :
    wordValue (upperSL (1 : R)) (lowerSL u 1) (schubertWord p q) * upperSL 1 =
      lowerSL u 1 * wordValue (upperSL 1) (lowerSL u 1) (schubertWord p q) := by
  apply Subtype.ext
  change ((wordValue (upperSL (1 : R)) (lowerSL u 1) (schubertWord p q) : SL2 R) : Mat R) * upper 1 =
    lower u 1 * ((wordValue (upperSL (1 : R)) (lowerSL u 1) (schubertWord p q) : SL2 R) : Mat R)
  rw [signed_wordValue_matrix u _ (schubert_signed p q)]
  exact (schubert_relation_iff u h).2 ((polynomial_eval₂ p q u).symm.trans hu)

/-- Every root gives a homomorphism with the specified meridian images. -/
def rootRepresentation {R : Type*} [CommRing R] (u : R) {p q : ℕ}
    (h : ValidSchubert p q) (hu : (polynomial p q).eval₂ (Int.castRingHom R) u = 0) :
    SchubertGroup p q →* SL2 R :=
  schubertHom p q (upperSL 1) (lowerSL u 1) (root_relation u h hu)

@[simp] theorem rootRepresentation_upper {R : Type*} [CommRing R] (u : R) {p q : ℕ}
    (h : ValidSchubert p q) (hu : (polynomial p q).eval₂ (Int.castRingHom R) u = 0) :
    rootRepresentation u h hu (PresentedGroup.of true) = upperSL 1 := by
  simp [rootRepresentation, sendGenerator]

@[simp] theorem rootRepresentation_lower {R : Type*} [CommRing R] (u : R) {p q : ℕ}
    (h : ValidSchubert p q) (hu : (polynomial p q).eval₂ (Int.castRingHom R) u = 0) :
    rootRepresentation u h hu (PresentedGroup.of false) = lowerSL u 1 := by
  simp [rootRepresentation, sendGenerator]

end JonesRec.Character.Riley

#print axioms JonesRec.Character.Riley.rootRepresentation
