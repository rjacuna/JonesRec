import Mathlib

/-! Sparse coefficient lists are the semantic input; packed values are evaluations
of these lists, not replacement definitions for the original polynomials. -/
namespace JonesRec.Recon.SparseHornerPolynomial
open Polynomial

/-- Exponents are descending, with duplicates allowed. -/
def descendingFrom {R : Type*} (top : ℕ) : List (ℕ × R) → Bool
  | [] => true
  | (n, _) :: rest => decide (n ≤ top) && descendingFrom n rest

def descending {R : Type*} : List (ℕ × R) → Bool
  | [] => true
  | (n, _) :: rest => descendingFrom n rest

/-- The ordinary sparse polynomial, independent of the evaluation algorithm. -/
noncomputable def denote {R : Type*} [Semiring R] : List (ℕ × R) → R[X]
  | [] => 0
  | (n, a) :: rest => monomial n a + denote rest

/-- Running Horner accumulator at the current exponent. -/
def hornerAux {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (x : S) : ℕ → S → List (ℕ × R) → S
  | n, acc, [] => acc * x ^ n
  | n, acc, (m, a) :: rest => hornerAux f x m (acc * x ^ (n-m) + f a) rest

def sparseHornerEval {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (x : S) : List (ℕ × R) → S
  | [] => 0
  | (n, a) :: rest => hornerAux f x n (f a) rest

theorem hornerAux_correct {R S : Type*} [Semiring R] [CommSemiring S]
    (f : R →+* S) (x : S) (l : List (ℕ × R)) (n : ℕ) (acc : S)
    (h : descendingFrom n l = true) :
    hornerAux f x n acc l = acc * x^n + (denote l).eval₂ f x := by
  induction l generalizing n acc with
  | nil => simp [hornerAux, denote]
  | cons p rest ih =>
    rcases p with ⟨m,a⟩
    simp only [descendingFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [hornerAux, ih _ _ h.2]
    simp only [denote, eval₂_add, eval₂_monomial]
    rw [add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel h.1]
    simp only [add_assoc]

theorem sparseHornerEval_correct {R S : Type*} [Semiring R] [CommSemiring S]
    (f : R →+* S) (x : S) (l : List (ℕ × R)) (h : descending l = true) :
    sparseHornerEval f x l = (denote l).eval₂ f x := by
  cases l with
  | nil => simp [sparseHornerEval, denote]
  | cons p rest =>
    rcases p with ⟨n,a⟩
    exact (hornerAux_correct f x rest n (f a) h).trans (by simp [denote])

/-- Evaluation at one is the sum of the nonnegative coefficients. -/
def mass (l : List (ℕ × ℕ)) : ℕ := (l.map Prod.snd).sum

theorem eval_one_eq_mass (l : List (ℕ × ℕ)) : (denote l).eval 1 = mass l := by
  induction l with
  | nil => simp [denote, mass]
  | cons p rest ih =>
    rcases p with ⟨n,a⟩
    simpa [denote, mass] using congrArg (fun z => a + z) ih

/-- A sparse list whose exponents are bounded defines a polynomial in that box. -/
theorem natDegree_le {R : Type*} [Semiring R] (l : List (ℕ × R)) (D : ℕ)
    (h : ∀ p ∈ l, p.1 ≤ D) : (denote l).natDegree ≤ D := by
  induction l with
  | nil => simp [denote]
  | cons p rest ih =>
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_monomial_le _).trans (h p (by simp))
    · exact ih (fun p hp => h p (by simp [hp]))

/-- Power-of-two specialization uses shifts instead of recomputing large powers. -/
def shiftAux (bits : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → ℕ
  | n, acc, [] => acc <<< (bits*n)
  | n, acc, (m,a) :: rest => shiftAux bits m ((acc <<< (bits*(n-m))) + a) rest

def sparseShiftEval (bits : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (n,a) :: rest => shiftAux bits n a rest

theorem shiftAux_eq (bits n acc : ℕ) (l : List (ℕ × ℕ)) :
    shiftAux bits n acc l = hornerAux (RingHom.id ℕ) (2^bits) n acc l := by
  induction l generalizing n acc with
  | nil => simp [shiftAux, hornerAux, Nat.shiftLeft_eq, pow_mul]
  | cons p rest ih =>
    rcases p with ⟨m,a⟩
    simp only [shiftAux, hornerAux, ih, Nat.shiftLeft_eq, pow_mul, RingHom.id_apply]

theorem sparseShiftEval_correct (bits : ℕ) (l : List (ℕ × ℕ))
    (h : descending l = true) : sparseShiftEval bits l = (denote l).eval (2^bits) := by
  have he : sparseShiftEval bits l = sparseHornerEval (RingHom.id ℕ) (2^bits) l := by
    cases l with
    | nil => rfl
    | cons p rest => exact shiftAux_eq bits p.1 p.2 rest
  rw [he, sparseHornerEval_correct _ _ _ h]
  rfl

theorem descendingFrom_map {R S : Type*} (f : R → S) (n : ℕ)
    (l : List (ℕ × R)) :
    descendingFrom n (l.map (fun p => (p.1, f p.2))) = descendingFrom n l := by
  induction l generalizing n with
  | nil => rfl
  | cons p rest ih => simp [descendingFrom, ih]

theorem descending_map {R S : Type*} (f : R → S) (l : List (ℕ × R)) :
    descending (l.map (fun p => (p.1, f p.2))) = descending l := by
  cases l with
  | nil => rfl
  | cons p rest => exact descendingFrom_map f p.1 rest

/-- Inner exponents are powers of X; outer exponents are powers of X^stride. -/
noncomputable def nestedDenote {R : Type*} [CommSemiring R]
    (stride : ℕ) (groups : List (ℕ × List (ℕ × R))) : R[X] :=
  (denote (groups.map (fun p => (p.1, denote p.2)))).eval (X^stride)

def nestedShiftEval (bits stride : ℕ) (groups : List (ℕ × List (ℕ × ℕ))) : ℕ :=
  sparseShiftEval (bits*stride)
    (groups.map (fun p => (p.1, sparseShiftEval bits p.2)))

theorem nestedDenote_eval {R : Type*} [CommSemiring R] (stride : ℕ)
    (groups : List (ℕ × List (ℕ × R))) (x : R) :
    (nestedDenote stride groups).eval x =
      (denote (groups.map (fun p => (p.1, (denote p.2).eval x)))).eval (x^stride) := by
  induction groups with
  | nil => simp [nestedDenote, denote]
  | cons p rest ih =>
    rcases p with ⟨n,l⟩
    simpa [nestedDenote, denote] using
      congrArg (fun z => (denote l).eval x * (x^stride)^n + z) ih

theorem nestedShiftEval_correct (bits stride : ℕ)
    (groups : List (ℕ × List (ℕ × ℕ)))
    (houter : descending groups = true)
    (hinner : ∀ p ∈ groups, descending p.2 = true) :
    nestedShiftEval bits stride groups = (nestedDenote stride groups).eval (2^bits) := by
  rw [nestedShiftEval, sparseShiftEval_correct _ _ (by rw [descending_map]; exact houter)]
  rw [nestedDenote_eval, pow_mul]
  congr 2
  apply List.map_congr_left
  intro p hp
  rw [sparseShiftEval_correct _ _ (hinner p hp)]

/-- Both levels are checked with linear adjacent comparisons. -/
def nestedDescending {R : Type*} (groups : List (ℕ × List (ℕ × R))) : Bool :=
  descending groups && groups.all (fun p => descending p.2)

theorem nestedShiftEval_correct_of_check (bits stride : ℕ)
    (groups : List (ℕ × List (ℕ × ℕ))) (h : nestedDescending groups = true) :
    nestedShiftEval bits stride groups = (nestedDenote stride groups).eval (2^bits) := by
  simp only [nestedDescending, Bool.and_eq_true, List.all_eq_true] at h
  exact nestedShiftEval_correct bits stride groups h.1 h.2

/-- Total nonnegative coefficient mass, before any Kronecker collisions. -/
def nestedMass (groups : List (ℕ × List (ℕ × ℕ))) : ℕ :=
  (groups.map (fun p => mass p.2)).sum

theorem nestedDenote_eval_one (stride : ℕ) (groups : List (ℕ × List (ℕ × ℕ))) :
    (nestedDenote stride groups).eval 1 = nestedMass groups := by
  rw [nestedDenote_eval]
  simp [eval_one_eq_mass, mass, nestedMass, List.map_map, Function.comp_def]

/-- Preserve the original exponent lists while changing coefficients. -/
def mapGroups {R S : Type*} (f : R → S)
    (groups : List (ℕ × List (ℕ × R))) : List (ℕ × List (ℕ × S)) :=
  groups.map (fun p => (p.1, p.2.map (fun a => (a.1, f a.2))))

def positiveGroups := mapGroups Int.toNat
def negativeGroups := mapGroups (fun a : ℤ => (-a).toNat)

theorem denote_signed_split (l : List (ℕ × ℤ)) :
    denote l = (denote (l.map (fun a => (a.1, a.2.toNat)))).map (Nat.castRingHom ℤ) -
      (denote (l.map (fun a => (a.1, (-a.2).toNat)))).map (Nat.castRingHom ℤ) := by
  induction l with
  | nil => simp [denote]
  | cons p rest ih =>
    rcases p with ⟨n,a⟩
    have ha : a = (a.toNat : ℤ) - ((-a).toNat : ℤ) := by omega
    simp only [List.map_cons, denote, Polynomial.map_add, Polynomial.map_monomial]
    have hm := congrArg (fun z : ℤ => monomial n z) ha
    simp only [map_sub] at hm
    change monomial n a + denote rest =
      monomial n (a.toNat : ℤ) + _ - (monomial n ((-a).toNat : ℤ) + _)
    rw [ih, hm]
    abel

theorem nestedDenote_cons {R : Type*} [CommSemiring R] (stride n : ℕ)
    (a : List (ℕ × R)) (g : List (ℕ × List (ℕ × R))) :
    nestedDenote stride ((n,a)::g) = denote a * (X^stride)^n + nestedDenote stride g := by
  simp [nestedDenote, denote]

theorem nestedDenote_signed_split (stride : ℕ)
    (groups : List (ℕ × List (ℕ × ℤ))) :
    nestedDenote stride groups =
      (nestedDenote stride (positiveGroups groups)).map (Nat.castRingHom ℤ) -
      (nestedDenote stride (negativeGroups groups)).map (Nat.castRingHom ℤ) := by
  induction groups with
  | nil => simp [nestedDenote, positiveGroups, negativeGroups, mapGroups, denote]
  | cons p rest ih =>
    rcases p with ⟨n,l⟩
    simp only [positiveGroups, negativeGroups, mapGroups, List.map_cons] at ih ⊢
    simp only [nestedDenote_cons, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_mul]
    simp only [Polynomial.map_pow, Polynomial.map_X]
    rw [denote_signed_split, ih]
    ring

theorem nestedDescending_mapGroups {R S : Type*} (f : R → S)
    (groups : List (ℕ × List (ℕ × R))) :
    nestedDescending (mapGroups f groups) = nestedDescending groups := by
  simp [nestedDescending, mapGroups, descending_map, List.all_map, Function.comp_def]

/-- Absolute coefficient mass of the original signed data. -/
def signedMass (groups : List (ℕ × List (ℕ × ℤ))) : ℕ :=
  nestedMass (mapGroups Int.natAbs groups)

theorem signedMass_eq (groups : List (ℕ × List (ℕ × ℤ))) :
    signedMass groups = nestedMass (positiveGroups groups) + nestedMass (negativeGroups groups) := by
  have hi (l : List (ℕ × ℤ)) :
      mass (l.map (fun a => (a.1, a.2.natAbs))) =
        mass (l.map (fun a => (a.1, a.2.toNat))) +
        mass (l.map (fun a => (a.1, (-a.2).toNat))) := by
    induction l with
    | nil => simp [mass]
    | cons p rest ih =>
      rcases p with ⟨n,a⟩
      have ha : a.natAbs = a.toNat + (-a).toNat := by omega
      simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
      omega
  induction groups with
  | nil => simp [signedMass, nestedMass, positiveGroups, negativeGroups, mapGroups]
  | cons p rest ih =>
    rcases p with ⟨n,l⟩
    simp only [signedMass, nestedMass, positiveGroups, negativeGroups, mapGroups,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [hi]
    omega

/-- Alternate multiplication/power backend for kernel checking. Both this backend
and the shift backend have the same proved semantics; their performance depends
on the input and should be measured rather than inferred from their definitions. -/
def nestedPowerEval (bits stride : ℕ) (groups : List (ℕ × List (ℕ × ℕ))) : ℕ :=
  sparseHornerEval (RingHom.id ℕ) (2^(bits*stride))
    (groups.map (fun p => (p.1, sparseHornerEval (RingHom.id ℕ) (2^bits) p.2)))

theorem nestedPowerEval_correct (bits stride : ℕ)
    (groups : List (ℕ × List (ℕ × ℕ)))
    (houter : descending groups = true)
    (hinner : ∀ p ∈ groups, descending p.2 = true) :
    nestedPowerEval bits stride groups = (nestedDenote stride groups).eval (2^bits) := by
  rw [nestedPowerEval, sparseHornerEval_correct _ _ _
    (by rw [descending_map]; exact houter)]
  change (denote (groups.map (fun p =>
    (p.1, sparseHornerEval (RingHom.id ℕ) (2^bits) p.2)))).eval (2^(bits*stride)) = _
  rw [nestedDenote_eval, pow_mul]
  congr 2
  apply List.map_congr_left
  intro p hp
  rw [sparseHornerEval_correct _ _ _ (hinner p hp)]
  rfl

theorem nestedPowerEval_correct_of_check (bits stride : ℕ)
    (groups : List (ℕ × List (ℕ × ℕ))) (h : nestedDescending groups = true) :
    nestedPowerEval bits stride groups = (nestedDenote stride groups).eval (2^bits) := by
  simp only [nestedDescending, Bool.and_eq_true, List.all_eq_true] at h
  exact nestedPowerEval_correct bits stride groups h.1 h.2

end JonesRec.Recon.SparseHornerPolynomial
