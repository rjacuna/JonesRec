import JonesRec.Character.Riley

/-!
# The eigenvalue family and its parabolic specialization

The coefficient ring is `Q[u][s,s⁻¹]`.  Keeping this family separate from
`Riley.polynomial` prevents a factorization of the fiber `s=1` from being
mistaken for a decomposition of the full character variety.  No quotient
by conjugation or topological identification is asserted here.
-/

namespace JonesRec.Character.Riley

open Polynomial

def upperDiagonal {R : Type*} [CommRing R] (s t : R) : Mat R := !![s, 1; 0, t]

def lowerDiagonal {R : Type*} [CommRing R] (s t u : R) : Mat R := !![s, 0; -u, t]

/-- For exponent `1` use the meridian; for `-1` its inverse when `s*t=1`.
Only these exponents occur in a Schubert word. The definition on other
integers is used only to make the specialization lemma unconditional. -/
def diagonalLetter {R : Type*} [CommRing R] (s t u : R) (a : Bool × ℤ) : Mat R :=
  let v := if a.2 = 1 then s else t
  let z := if a.2 = 1 then t else s
  if a.1 then !![v, (a.2 : R); 0, z] else !![v, 0; -(a.2 : R) * u, z]

def diagonalWord {R : Type*} [CommRing R] (s t u : R) (w : List (Bool × ℤ)) : Mat R :=
  (w.map (diagonalLetter s t u)).prod

theorem diagonalLetter_one {R : Type*} [CommRing R] (u : R) (a : Bool × ℤ) :
    diagonalLetter 1 1 u a = letter u a := by
  rcases a with ⟨b, e⟩
  cases b <;> simp [diagonalLetter, letter, upper, lower]

theorem diagonalWord_one {R : Type*} [CommRing R] (u : R) (w : List (Bool × ℤ)) :
    diagonalWord 1 1 u w = wordMatrix u w := by
  have h : diagonalLetter 1 1 u = letter u := funext (diagonalLetter_one u)
  simp [diagonalWord, wordMatrix, h]

theorem diagonalWord_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s t u : R) (w : List (Bool × ℤ)) :
    (diagonalWord s t u w).map f = diagonalWord (f s) (f t) (f u) w := by
  induction w with
  | nil => simp [diagonalWord, Matrix.map_one f f.map_zero f.map_one]
  | cons a w ih =>
    simp only [diagonalWord, List.map_cons, List.prod_cons] at *
    rw [Matrix.map_mul, ih]
    congr 1
    rcases a with ⟨b, e⟩
    cases b <;> by_cases h : e = 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [diagonalLetter, h]

theorem diagonal_relation_iff {R : Type*} [CommRing R] (s t u : R) (W : Mat R) :
    W * upperDiagonal s t = lowerDiagonal s t u * W ↔
      W 0 0 + (t - s) * W 0 1 = 0 ∧ W 1 0 = -u * W 0 1 := by
  constructor
  · intro h
    have h01 := congrArg (fun M : Mat R => M 0 1) h
    have h11 := congrArg (fun M : Mat R => M 1 1) h
    simp [upperDiagonal, lowerDiagonal, Matrix.mul_apply, Fin.sum_univ_two] at h01 h11
    constructor
    · linear_combination h01
    · linear_combination h11
  · rintro ⟨hp, hs⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperDiagonal, lowerDiagonal, Matrix.mul_apply, Fin.sum_univ_two, hs]
    · ring
    · linear_combination hp
    · linear_combination u * hp
    · ring

abbrev FamilyRing := LaurentPolynomial ℚ[X]

noncomputable def eigenvalue : FamilyRing := LaurentPolynomial.T 1
noncomputable def inverseEigenvalue : FamilyRing := LaurentPolynomial.T (-1)
noncomputable def rileyVariable : FamilyRing := LaurentPolynomial.C X

theorem eigenvalue_mul_inverse : eigenvalue * inverseEigenvalue = 1 := by
  rw [eigenvalue, inverseEigenvalue, ← LaurentPolynomial.T_add]
  norm_num

noncomputable def familyWord (p q : ℕ) : Mat FamilyRing :=
  diagonalWord eigenvalue inverseEigenvalue rileyVariable (schubertWord p q)

noncomputable def familyPolynomial (p q : ℕ) : FamilyRing :=
  familyWord p q 0 0 + (inverseEigenvalue - eigenvalue) * familyWord p q 0 1

/-- Evaluation at `s=1`, leaving `u` as a polynomial variable. -/
noncomputable def parabolicSpecialization : FamilyRing →+* ℚ[X] :=
  LaurentPolynomial.eval₂ (RingHom.id _) 1

theorem specialize_eigenvalue : parabolicSpecialization eigenvalue = 1 := by
  simp [parabolicSpecialization, eigenvalue, LaurentPolynomial.eval₂_T]

theorem specialize_inverse : parabolicSpecialization inverseEigenvalue = 1 := by
  simp [parabolicSpecialization, inverseEigenvalue, LaurentPolynomial.eval₂_T]

theorem specialize_variable : parabolicSpecialization rileyVariable = X := by
  simp [parabolicSpecialization, rileyVariable, LaurentPolynomial.eval₂_C]

theorem familyWord_specialization (p q : ℕ) :
    (familyWord p q).map parabolicSpecialization = wordMatrix (X : ℚ[X]) (schubertWord p q) := by
  rw [familyWord, diagonalWord_map, specialize_eigenvalue, specialize_inverse,
    specialize_variable, diagonalWord_one]

/-- The parabolic polynomial is a fiber of the two-variable family. -/
theorem familyPolynomial_specialization (p q : ℕ) :
    parabolicSpecialization (familyPolynomial p q) =
      (polynomial p q).map (Int.castRingHom ℚ) := by
  have hword := congrArg (fun M : Mat ℚ[X] => M 0 0) (familyWord_specialization p q)
  have hint := congrArg (fun M : Mat ℚ[X] => M 0 0)
    (wordMatrix_map (Polynomial.mapRingHom (Int.castRingHom ℚ)) (X : ℤ[X]) (schubertWord p q))
  simp only [familyPolynomial, map_add, map_mul, map_sub, specialize_inverse,
    specialize_eigenvalue, sub_self, zero_mul, add_zero]
  exact hword.trans (by simpa [polynomial] using hint.symm)

end JonesRec.Character.Riley

#print axioms JonesRec.Character.Riley.familyPolynomial_specialization
