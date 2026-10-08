import JonesRec.Character.RileyFamily

/-!
# The symmetry behind Riley's single relator equation

The weighted transpose argument uses no division by the parameter, so it is
valid over arbitrary commutative rings, including at the parabolic parameter 0.
-/

namespace JonesRec.Character.Riley

def swapLetter (a : Bool × ℤ) : Bool × ℤ := (!a.1, a.2)
def mirrorWord (w : List (Bool × ℤ)) : List (Bool × ℤ) := w.reverse.map swapLetter

def weight {R : Type*} [CommRing R] (u : R) : Mat R := !![-u, 0; 0, 1]

theorem weighted_letter {R : Type*} [CommRing R] (u : R) (a : Bool × ℤ) :
    weight u * letter u a = (letter u (swapLetter a)).transpose * weight u := by
  rcases a with ⟨b, e⟩
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [weight, letter, swapLetter, upper, lower, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem weighted_prod {R : Type*} [CommRing R] (D : Mat R)
    (f : (Bool × ℤ) → Mat R)
    (hf : ∀ a, D * f a = (f (swapLetter a)).transpose * D) (w : List (Bool × ℤ)) :
    D * (w.map f).prod = ((mirrorWord w).map f).prod.transpose * D := by
  induction w with
  | nil => simp [mirrorWord]
  | cons a w ih =>
    simp only [mirrorWord, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [Matrix.transpose_mul, ← mul_assoc, hf, mul_assoc, ih, ← mul_assoc]

theorem symmetry_of_mirror {R : Type*} [CommRing R] (u : R) (w : List (Bool × ℤ))
    (hw : mirrorWord w = w) : wordMatrix u w 1 0 = -u * wordMatrix u w 0 1 := by
  have h := weighted_prod (weight u) (letter u) (weighted_letter u) w
  rw [hw] at h
  have hh := congrArg (fun M : Mat R => M 0 1) h
  simpa [weight, wordMatrix, Matrix.mul_apply, Fin.sum_univ_two] using hh.symm

theorem weighted_diagonal_letter {R : Type*} [CommRing R] (s t u : R) (a : Bool × ℤ) :
    weight u * diagonalLetter s t u a =
      (diagonalLetter s t u (swapLetter a)).transpose * weight u := by
  rcases a with ⟨b, e⟩
  cases b <;> by_cases h : e = 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [weight, diagonalLetter, swapLetter, h, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem diagonal_symmetry_of_mirror {R : Type*} [CommRing R] (s t u : R)
    (w : List (Bool × ℤ)) (hw : mirrorWord w = w) :
    diagonalWord s t u w 1 0 = -u * diagonalWord s t u w 0 1 := by
  have h := weighted_prod (weight u) (diagonalLetter s t u) (weighted_diagonal_letter s t u) w
  rw [hw] at h
  have hh := congrArg (fun M : Mat R => M 0 1) h
  simpa [weight, diagonalWord, Matrix.mul_apply, Fin.sum_univ_two] using hh.symm

/-- The floor exponents at reflected positions sum to `q-1`. -/
theorem reflected_floor {p q i : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hi : 0 < i) (hip : i < p) (hcop : p.Coprime q) :
    (p - i) * q / p + i * q / p = q - 1 := by
  have hn : ¬ p ∣ i * q := by
    intro h
    have hpi : p ∣ i := hcop.dvd_of_dvd_mul_right h
    exact (Nat.not_dvd_of_pos_of_lt hi hip) hpi
  have hr : 0 < (i * q) % p := Nat.pos_of_ne_zero (fun h => hn (Nat.dvd_of_mod_eq_zero h))
  have hpos : 0 < i * q := Nat.mul_pos hi hq
  have hsub : i * q - 1 + 1 = i * q := by omega
  have hlt : i * q < p * q := Nat.mul_lt_mul_of_pos_right hip hq
  have hpred : (i * q - 1) / p = i * q / p := by
    apply Nat.div_eq_of_lt_le
    · have hm := Nat.mod_add_div (i * q) p
      nlinarith
    · have hm := Nat.mod_add_div (i * q) p
      have hrlt := Nat.mod_lt (i * q) hp
      nlinarith
  have h := Nat.mul_sub_div (i * q - 1) p q (by omega)
  rw [show i * q - 1 + 1 = i * q by omega, hpred, ← Nat.sub_mul] at h
  have hsmall : i * q / p < q := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using hlt)
  omega

/-- Odd Schubert data produce a word fixed by reversal and generator exchange. -/
theorem schubertWord_mirror {p q : ℕ} (h : ValidSchubert p q) :
    mirrorWord (schubertWord p q) = schubertWord p q := by
  rcases h with ⟨hp, hpodd, hq, hqp, hqodd, hcop⟩
  apply List.ext_getElem
  · simp [mirrorWord]
  · intro i hi hi'
    have hip : i < p - 1 := by simpa [schubertWord] using hi'
    have hf := reflected_floor (by omega : 0 < p) hq (by omega : 0 < i + 1)
      (by omega : i + 1 < p) hcop
    simp only [mirrorWord, List.getElem_map, List.getElem_reverse, schubertWord,
      List.length_map, List.length_range, List.getElem_map, List.getElem_range,
      swapLetter, Prod.mk.injEq]
    constructor
    · have hb : (p - 1 - 1 - i + 1) % 2 ≠ (i + 1) % 2 := by omega
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
      omega
    · have he : ((p - 1 - 1 - i + 1) * q / p) % 2 = ((i + 1) * q / p) % 2 := by
        have hidx : p - 1 - 1 - i + 1 = p - (i + 1) := by omega
        rw [hidx]
        omega
      rw [he]

theorem schubert_symmetry {R : Type*} [CommRing R] (u : R) {p q : ℕ}
    (h : ValidSchubert p q) :
    wordMatrix u (schubertWord p q) 1 0 = -u * wordMatrix u (schubertWord p q) 0 1 :=
  symmetry_of_mirror u _ (schubertWord_mirror h)

theorem schubert_relation_iff {R : Type*} [CommRing R] (u : R) {p q : ℕ}
    (h : ValidSchubert p q) :
    wordMatrix u (schubertWord p q) * upper 1 =
      lower u 1 * wordMatrix u (schubertWord p q) ↔
    wordMatrix u (schubertWord p q) 0 0 = 0 := by
  rw [relation_iff, and_iff_left (schubert_symmetry u h)]

theorem family_relation_iff {p q : ℕ} (h : ValidSchubert p q) :
    familyWord p q * upperDiagonal eigenvalue inverseEigenvalue =
      lowerDiagonal eigenvalue inverseEigenvalue rileyVariable * familyWord p q ↔
    familyPolynomial p q = 0 := by
  rw [diagonal_relation_iff]
  exact and_iff_left (diagonal_symmetry_of_mirror _ _ _ _ (schubertWord_mirror h))

end JonesRec.Character.Riley

#print axioms JonesRec.Character.Riley.schubert_relation_iff
#print axioms JonesRec.Character.Riley.family_relation_iff
