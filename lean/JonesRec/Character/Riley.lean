import Mathlib

/-!
# Riley words, with an explicit convention

For odd coprime `p,q`, `0 < q < p`, use the presentation `w x = y w`, where
`w = x^ε₁ y^ε₂ … y^ε_(p-1)` and `εᵢ = (-1)^⌊iq/p⌋`.  The meridians are
`x = !![1,1;0,1]`, `y = !![1,0;-u,1]`.  The parabolic Riley polynomial is
the upper left entry of `w`.  These are algebraic definitions: identifying
this presentation with a knot complement is an external topological theorem.

`relation_iff` checks the actual matrix relator, including the off-diagonal
condition.  A polynomial factorization alone is not a character-component
count and is not an Ore minimality certificate.
-/

namespace JonesRec.Character.Riley

open Polynomial

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

def upper {R : Type*} [CommRing R] (e : R) : Mat R := !![1, e; 0, 1]

def lower {R : Type*} [CommRing R] (u e : R) : Mat R := !![1, 0; -e * u, 1]

/-- `true` denotes the upper meridian, `false` the lower meridian. -/
def letter {R : Type*} [CommRing R] (u : R) (a : Bool × ℤ) : Mat R :=
  if a.1 then upper (a.2 : R) else lower u (a.2 : R)

def wordMatrix {R : Type*} [CommRing R] (u : R) (w : List (Bool × ℤ)) : Mat R :=
  (w.map (letter u)).prod

def ValidSchubert (p q : ℕ) : Prop :=
  1 < p ∧ p % 2 = 1 ∧ 0 < q ∧ q < p ∧ q % 2 = 1 ∧ p.Coprime q

def schubertWord (p q : ℕ) : List (Bool × ℤ) :=
  (List.range (p - 1)).map fun i =>
    ((i + 1) % 2 == 1, if ((i + 1) * q / p) % 2 = 0 then 1 else -1)

noncomputable def polynomial (p q : ℕ) : ℤ[X] :=
  wordMatrix X (schubertWord p q) 0 0

theorem upper_mul {R : Type*} [CommRing R] (e f : R) :
    upper e * upper f = upper (e + f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem lower_mul {R : Type*} [CommRing R] (u e f : R) :
    lower u e * lower u f = lower u (e + f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem upper_det {R : Type*} [CommRing R] (e : R) : (upper e).det = 1 := by
  simp [upper, Matrix.det_fin_two]

theorem lower_det {R : Type*} [CommRing R] (u e : R) : (lower u e).det = 1 := by
  simp [lower, Matrix.det_fin_two]

/-- The scalar equation and the symmetry condition are exactly the matrix relator. -/
theorem relation_iff {R : Type*} [CommRing R] (u : R) (W : Mat R) :
    W * upper 1 = lower u 1 * W ↔ W 0 0 = 0 ∧ W 1 0 = -u * W 0 1 := by
  constructor
  · intro h
    have h01 := congrArg (fun M : Mat R => M 0 1) h
    have h11 := congrArg (fun M : Mat R => M 1 1) h
    simp [upper, lower, Matrix.mul_apply, Fin.sum_univ_two] at h01 h11
    exact ⟨h01, by simpa only [neg_mul] using h11⟩
  · rintro ⟨h00, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper, lower, Matrix.mul_apply, Fin.sum_univ_two, h00, h10]

/-- Functorial evaluation of the word; in particular specialization is exact. -/
theorem wordMatrix_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : R) (w : List (Bool × ℤ)) :
    (wordMatrix u w).map f = wordMatrix (f u) w := by
  induction w with
  | nil => simp [wordMatrix, Matrix.map_one f f.map_zero f.map_one]
  | cons a w ih =>
    simp only [wordMatrix, List.map_cons, List.prod_cons] at *
    rw [Matrix.map_mul, ih]
    congr 1
    rcases a with ⟨b, e⟩
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [letter, upper, lower]

theorem polynomial_eval (p q : ℕ) (u : ℤ) :
    (polynomial p q).eval u = wordMatrix u (schubertWord p q) 0 0 := by
  simpa [polynomial] using congrArg (fun M : Mat ℤ => M 0 0)
    (wordMatrix_map (Polynomial.evalRingHom u) X (schubertWord p q))

end JonesRec.Character.Riley
