import JonesRec.Ore.Sys.System

/-!
# Polynomial arithmetic modulo a monic polynomial, on coefficient lists

The computable layer under `native_decide` certificates (`JonesRec/Ore/Native/`): a polynomial is a coefficient list
(`Sys.polyL`, constant term first) over any commutative ring `R`, and `M` a monic list of degree `e`
(`MonicL M e`: length `e + 1`, last coefficient `1`).  Reduction modulo `M` (`redL`, Horner's scheme: one
subtraction of a multiple of `M` per coefficient), products and powers modulo `M` (`mulModL`, `powModL`, binary
exponentiation with explicit fuel).  Their meaning is stated in the quotient ring `R[X] ⧸ (polyL M)` through
`phiM M l = mk (polyL l)`: `phiM_redL`, `phiM_mulModL`, `phiM_powModL`, `phiM_paddL`, `phiM_pmulL`, and `phiM_eq_zero_iff`
(`phiM M l = 0 ↔ polyL M ∣ polyL l`).

**Headlines** (namespace `JonesRec.Ore.Native`).
* `redL`, `mulModL`, `powModL`, `negL`, `sumL`; **`phiM_redL`**, **`phiM_mulModL`**, **`phiM_powModL`**, `phiM_negL`, `phiM_sumL`.
* `phiM_eq_zero_iff`, `polyL_eq_zero_of_all`, `polyL_map_intCast'` (`polyL (l.map Int.cast) = (polyOfList l).map _`
  over any commutative ring).

No `native_decide` here: every statement is proved.
-/

namespace JonesRec.Ore.Native

open Polynomial JonesRec.Ore JonesRec.Ore.Sys JonesRec.Ore.DCurv

section Lists

variable {R : Type*} [CommRing R]

/-- `w - c · m`, entrywise (padding with zeros). -/
def axpyL (c : R) : List R → List R → List R
  | w, [] => w
  | [], x :: m => (-(c * x)) :: axpyL c [] m
  | a :: w, x :: m => (a - c * x) :: axpyL c w m

lemma getD_axpyL (c : R) : ∀ (w m : List R) (i : ℕ), (axpyL c w m).getD i 0 = w.getD i 0 - c * m.getD i 0
  | w, [], i => by simp [axpyL]
  | [], x :: m, 0 => by simp [axpyL]
  | [], x :: m, i + 1 => by
    rw [axpyL, List.getD_cons_succ, getD_axpyL c [] m i, List.getD_cons_succ]; simp
  | a :: w, x :: m, 0 => by simp [axpyL]
  | a :: w, x :: m, i + 1 => by
    rw [axpyL, List.getD_cons_succ, getD_axpyL c w m i, List.getD_cons_succ, List.getD_cons_succ]

lemma polyL_axpyL (c : R) (w m : List R) : polyL (axpyL c w m) = polyL w - C c * polyL m := by
  ext i
  rw [coeff_polyL, getD_axpyL, coeff_sub, coeff_C_mul, coeff_polyL, coeff_polyL]

lemma polyL_take_of_zero {l : List R} {e : ℕ} (h : ∀ i, e ≤ i → l.getD i 0 = 0) :
    polyL (l.take e) = polyL l := by
  ext i
  rw [coeff_polyL, coeff_polyL]
  by_cases hi : i < e
  · simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  · rw [h i (by omega), List.getD_eq_default _ _ (by rw [List.length_take]; omega)]

omit [CommRing R] in
lemma length_take_le (l : List R) (e : ℕ) : (l.take e).length ≤ e := by
  rw [List.length_take]; omega

/-- `M` is monic of degree `e`, as a list: length `e + 1`, last coefficient `1`. -/
def MonicL (M : List R) (e : ℕ) : Prop := M.length = e + 1 ∧ M.getD e 0 = 1

instance [DecidableEq R] (M : List R) (e : ℕ) : Decidable (MonicL M e) := by unfold MonicL; infer_instance

/-- One step of the reduction: `w` (length `≤ e + 1`) minus `w_e · M`, truncated to length `e`. -/
def normL (M : List R) (e : ℕ) (w : List R) : List R := (axpyL (w.getD e 0) w M).take e

lemma polyL_normL {M : List R} {e : ℕ} (hM : MonicL M e) {w : List R} (hw : w.length ≤ e + 1) :
    polyL (normL M e w) = polyL w - C (w.getD e 0) * polyL M := by
  rw [normL, polyL_take_of_zero, polyL_axpyL]
  intro i hi
  rw [getD_axpyL]
  rcases Nat.eq_or_lt_of_le hi with rfl | hlt
  · rw [hM.2, mul_one, sub_self]
  · rw [List.getD_eq_default w 0 (show w.length ≤ i by omega),
      List.getD_eq_default M 0 (show M.length ≤ i by rw [hM.1]; omega)]
    ring

/-- **Reduction modulo the monic `M` of degree `e`** (Horner: `redL (a :: t) = normL (a :: redL t)`). -/
def redL (M : List R) (e : ℕ) : List R → List R
  | [] => []
  | a :: t => normL M e (a :: redL M e t)

lemma length_redL (M : List R) (e : ℕ) : ∀ u : List R, (redL M e u).length ≤ e
  | [] => by simp [redL]
  | a :: t => by rw [redL, normL]; exact length_take_le _ _

/-- The difference `polyL u - polyL (redL M e u)` is a multiple of `polyL M`. -/
theorem dvd_sub_redL {M : List R} {e : ℕ} (hM : MonicL M e) :
    ∀ u : List R, polyL M ∣ polyL u - polyL (redL M e u)
  | [] => by simp [redL, polyL]
  | a :: t => by
    obtain ⟨q, hq⟩ := dvd_sub_redL hM t
    have hlen : (a :: redL M e t).length ≤ e + 1 := by
      rw [List.length_cons]; have := length_redL M e t; omega
    rw [redL, polyL_normL hM hlen, polyL, polyL]
    refine ⟨X * q + C ((a :: redL M e t).getD e 0), ?_⟩
    have : polyL t = polyL (redL M e t) + polyL M * q := by rw [← hq]; ring
    rw [this]; ring

/-- A product modulo `M`. -/
def mulModL (M : List R) (e : ℕ) (u v : List R) : List R := redL M e (pmulL u v)

/-- `acc · bᵏ` modulo `M`, by binary exponentiation with `fuel` bits. -/
def powModL (M : List R) (e : ℕ) : ℕ → List R → ℕ → List R → List R
  | 0, _, _, acc => acc
  | fuel + 1, b, k, acc =>
    if k = 0 then acc else powModL M e fuel (mulModL M e b b) (k / 2) (if k % 2 = 1 then mulModL M e acc b else acc)

/-- Entrywise negation. -/
def negL (l : List R) : List R := l.map fun x => -x

lemma polyL_negL : ∀ l : List R, polyL (negL l) = -polyL l
  | [] => by simp [negL, polyL]
  | a :: l => by
    have := polyL_negL l
    simp only [negL, List.map_cons] at this ⊢
    rw [polyL, polyL, this, C_neg]; ring

/-- The sum of a list of coefficient lists. -/
def sumL (ls : List (List R)) : List R := ls.foldr paddL []

lemma polyL_sumL : ∀ ls : List (List R), polyL (sumL ls) = (ls.map polyL).sum
  | [] => by simp [sumL, polyL]
  | l :: ls => by
    have := polyL_sumL ls
    simp only [sumL, List.foldr_cons, List.map_cons, List.sum_cons] at this ⊢
    rw [polyL_paddL, this]

lemma polyL_eq_zero_of_all {l : List R} (h : ∀ c ∈ l, c = 0) : polyL l = 0 := by
  ext i
  rw [coeff_polyL, coeff_zero]
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · exact List.getD_eq_default _ _ (by omega)

/-- `polyL (l.map Int.cast) = (polyOfList l).map (Int.castRingHom R)`, over any commutative ring. -/
lemma polyL_map_intCast' : ∀ l : List ℤ,
    polyL (l.map (Int.cast : ℤ → R)) = (polyOfList l).map (Int.castRingHom R)
  | [] => by simp [polyL, polyOfList]
  | z :: l => by
    rw [List.map_cons, polyL, polyL_map_intCast' l, polyOfList, Polynomial.map_add, Polynomial.map_mul, map_C,
      Polynomial.map_X]
    rfl

end Lists

/-! ## Meaning in the quotient ring `R[X] ⧸ (M)` -/

section Quot

variable {R : Type*} [CommRing R]

/-- The class of `polyL l` modulo `polyL M`. -/
noncomputable def phiM (M l : List R) : R[X] ⧸ Ideal.span {polyL M} := Ideal.Quotient.mk _ (polyL l)

lemma phiM_eq_zero_iff (M l : List R) : phiM M l = 0 ↔ polyL M ∣ polyL l := by
  rw [phiM, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma phiM_eq_mk (M : List R) (l : List R) : phiM M l = Ideal.Quotient.mk (Ideal.span {polyL M}) (polyL l) := rfl

variable {M : List R} {e : ℕ}

theorem phiM_redL (hM : MonicL M e) (u : List R) : phiM M (redL M e u) = phiM M u := by
  rw [phiM, phiM, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  obtain ⟨q, hq⟩ := dvd_sub_redL hM u
  exact ⟨-q, by rw [mul_neg, ← hq]; ring⟩

lemma phiM_pmulL (u v : List R) : phiM M (pmulL u v) = phiM M u * phiM M v := by
  rw [phiM, phiM, phiM, polyL_pmulL, map_mul]

lemma phiM_paddL (u v : List R) : phiM M (paddL u v) = phiM M u + phiM M v := by
  rw [phiM, phiM, phiM, polyL_paddL, map_add]

lemma phiM_negL (u : List R) : phiM M (negL u) = -phiM M u := by
  rw [phiM, phiM, polyL_negL, map_neg]

lemma phiM_sumL (ls : List (List R)) : phiM M (sumL ls) = (ls.map (phiM M)).sum := by
  rw [phiM, polyL_sumL, map_list_sum, List.map_map]; rfl

theorem phiM_mulModL (hM : MonicL M e) (u v : List R) : phiM M (mulModL M e u v) = phiM M u * phiM M v := by
  rw [mulModL, phiM_redL hM, phiM_pmulL]

theorem phiM_powModL (hM : MonicL M e) : ∀ (fuel : ℕ) (b : List R) (k : ℕ) (acc : List R), k < 2 ^ fuel →
    phiM M (powModL M e fuel b k acc) = phiM M acc * phiM M b ^ k
  | 0, b, k, acc, h => by
    rw [pow_zero] at h
    rw [powModL, show k = 0 by omega, pow_zero, mul_one]
  | fuel + 1, b, k, acc, h => by
    rw [powModL]
    by_cases h0 : k = 0
    · rw [if_pos h0, h0, pow_zero, mul_one]
    · rw [if_neg h0, phiM_powModL hM fuel _ (k / 2) _ (by rw [pow_succ] at h; omega), phiM_mulModL hM]
      have hk : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      by_cases h2 : k % 2 = 1
      · rw [if_pos h2, phiM_mulModL hM]
        conv_rhs => rw [hk, h2, pow_add, pow_mul, pow_one, sq]
        ring
      · have h2' : k % 2 = 0 := by omega
        rw [if_neg h2]
        conv_rhs => rw [hk, h2', add_zero, pow_mul, sq]

end Quot

end JonesRec.Ore.Native
