import Mathlib

/-! # Kernel arithmetic by packing nonnegative polynomial coefficients

A base larger than every convolution coefficient prevents carries. One
big-natural multiplication then supplies any coefficient by division/modulo.
This is the arithmetic foundation of L9, independent of factor search.
-/
namespace JonesRec.Ore.PackedNat
open Polynomial

/-- Coefficient lists in ascending order. -/
noncomputable def poly : List ℕ → ℕ[X]
  | [] => 0
  | c :: l => C c + X * poly l

@[simp] theorem coeff_poly (l : List ℕ) (k : ℕ) : (poly l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [poly]
  | cons c l ih => cases k <;> simp [poly, ih, coeff_X_mul]

 theorem eval_poly (l : List ℕ) (b : ℕ) : (poly l).eval b = Nat.ofDigits b l := by
  induction l with
  | nil => simp [poly, Nat.ofDigits]
  | cons c l ih => simp [poly, Nat.ofDigits, ih]

/-- Digits of polynomial evaluation recover its coefficients when there are
no carries. Zero padding and base one are allowed by the stated bound. -/
theorem coeff_eq_digit (P : ℕ[X]) (b : ℕ) (hb : 0 < b)
    (hP : ∀ k, P.coeff k < b) (k : ℕ) :
    P.coeff k = (P.eval b / b ^ k) % b := by
  induction k generalizing P with
  | zero =>
    have he := congrArg (eval b) (X_mul_divX_add P)
    simp only [eval_add, eval_mul, eval_X, eval_C] at he
    rw [← he]
    simp [Nat.add_mod, Nat.mod_eq_of_lt (hP 0)]
  | succ k ih =>
    have he : P.eval b = b * P.divX.eval b + P.coeff 0 := by
      have h := congrArg (eval b) (X_mul_divX_add P)
      simpa using h.symm
    have hd : P.eval b / b = P.divX.eval b := by
      rw [he, Nat.add_div (by omega)]
      simp [Nat.div_eq_of_lt (hP 0), hb.ne', Nat.mod_lt _ hb]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hd, ← ih P.divX]
    · simp [coeff_divX]
    · intro i
      simpa [coeff_divX] using hP (i + 1)

 theorem coeff_mul_le (a : List ℕ) (P : ℕ[X]) (B : ℕ)
    (hP : ∀ k, P.coeff k ≤ B) (k : ℕ) :
    (poly a * P).coeff k ≤ a.sum * B := by
  induction a generalizing k with
  | nil => simp [poly]
  | cons c a ih =>
    rw [poly, add_mul, coeff_add, mul_assoc, coeff_C_mul, List.sum_cons, add_mul]
    apply add_le_add (Nat.mul_le_mul_left c (hP k))
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul]; exact ih k

 def maxCoeff : List ℕ → ℕ
  | [] => 0
  | c :: l => max c (maxCoeff l)

 theorem getD_le_maxCoeff (l : List ℕ) (k : ℕ) : l.getD k 0 ≤ maxCoeff l := by
  induction l generalizing k with
  | nil => simp [maxCoeff]
  | cons c l ih =>
    cases k with
    | zero => simp [maxCoeff]
    | succ k => exact le_trans (by simpa using ih k) (le_max_right c (maxCoeff l))

/-- Computable coefficient extraction using only list packing and Nat operations. -/
def productCoeff (b : ℕ) (a c : List ℕ) (k : ℕ) : ℕ :=
  (Nat.ofDigits b a * Nat.ofDigits b c / b ^ k) % b

 theorem productCoeff_eq (b : ℕ) (a c : List ℕ) (hb : a.sum * maxCoeff c < b) (k : ℕ) :
    productCoeff b a c k = (poly a * poly c).coeff k := by
  rw [coeff_eq_digit _ b (by omega)]
  · simp [productCoeff, eval_poly]
  · intro i
    exact lt_of_le_of_lt (coeff_mul_le a (poly c) (maxCoeff c)
      (fun j => by rw [coeff_poly]; exact getD_le_maxCoeff c j) i) hb

/-- A dot product needs one packed multiplication, with the second row reversed. -/
def dot (b : ℕ) (a c : List ℕ) : ℕ :=
  if a.isEmpty then 0 else productCoeff b a c.reverse (a.length - 1)

theorem dot_eq (b : ℕ) (a c : List ℕ) (hlen : a.length = c.length)
    (hb : a.sum * maxCoeff c.reverse < b) :
    dot b a c = ∑ i ∈ Finset.range a.length, a.getD i 0 * c.getD i 0 := by
  by_cases ha : a = []
  · simp [ha, dot]
  have hn : 0 < a.length := List.length_pos_iff.mpr ha
  rw [dot, if_neg (by simpa using ha), productCoeff_eq b a c.reverse hb,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (poly a).coeff i * (poly c.reverse).coeff j) (a.length - 1)]
  rw [show (a.length - 1).succ = a.length by omega]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [coeff_poly, coeff_poly, List.getD_reverse _ (by omega)]
  rw [show c.length - 1 - (a.length - 1 - i) = i by omega]

/-- Canonical-residue dot product; the carry-free base is computed from the rows. -/
def dotMod (p : ℕ) (a c : List ℕ) : ℕ :=
  dot (a.sum * maxCoeff c.reverse + 1) a c % p

theorem dotMod_eq (p : ℕ) (a c : List ℕ) (hlen : a.length = c.length) :
    (dotMod p a c : ZMod p) =
      ∑ i ∈ Finset.range a.length, (a.getD i 0 : ZMod p) * (c.getD i 0 : ZMod p) := by
  rw [dotMod, ZMod.natCast_mod, dot_eq _ a c hlen (by omega)]
  simp

/-- A row against a reversed column, with a shared base and supplied packed
integers. Packing can be checked once per row/column, then reused. -/
theorem supplied_dot_eq (p b : ℕ) (a c : List ℕ)
    (hlen : a.length = c.length) (ha : a ≠ [])
    (hb : a.sum * maxCoeff c.reverse < b) (pa pc : ℕ)
    (hpa : pa = Nat.ofDigits b a) (hpc : pc = Nat.ofDigits b c.reverse) :
    (((pa * pc / b ^ (a.length - 1)) % b % p : ℕ) : ZMod p) =
      ∑ i ∈ Finset.range a.length, (a.getD i 0 : ZMod p) * (c.getD i 0 : ZMod p) := by
  rw [ZMod.natCast_mod, hpa, hpc]
  have h := dot_eq b a c hlen hb
  rw [dot, if_neg (by simpa using ha), productCoeff] at h
  rw [h]
  simp

/-- Packed matrix-product certificates over a finite residue ring.
The rows and columns are packed once; each entry check is big-Nat arithmetic. -/
theorem matrix_mul_eq_of_packed (p b n : ℕ)
    (A B C : Matrix (Fin n) (Fin n) ℕ) (pa pc : Fin n → ℕ)
    (hpa : ∀ i, pa i = Nat.ofDigits b (List.ofFn (A i)))
    (hpc : ∀ j, pc j = Nat.ofDigits b (List.ofFn (fun i => B i j)).reverse)
    (hbound : ∀ i j, (List.ofFn (A i)).sum *
      maxCoeff (List.ofFn (fun k => B k j)).reverse < b)
    (hcheck : ∀ i j, (pa i * pc j / b ^ (n - 1)) % b % p = C i j % p) :
    (A.map (Nat.cast : ℕ → ZMod p)) * B.map (Nat.cast : ℕ → ZMod p) =
      C.map (Nat.cast : ℕ → ZMod p) := by
  ext i j
  have hi := i.isLt
  have h := supplied_dot_eq p b (List.ofFn (A i)) (List.ofFn (fun k => B k j))
    (by simp) (by simp; omega) (hbound i j) (pa i) (pc j) (hpa i) (hpc j)
  simp only [List.length_ofFn, hcheck, ZMod.natCast_mod] at h
  rw [Matrix.mul_apply]
  change (∑ k : Fin n, (A i k : ZMod p) * (B k j : ZMod p)) = (C i j : ZMod p)
  rw [h]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp [k.isLt]

/-- An inverse certificate checked with packed products proves nonsingularity. -/
theorem det_ne_zero_of_packed (p b n : ℕ) [Fact p.Prime]
    (A B : Matrix (Fin n) (Fin n) ℕ) (pa pc : Fin n → ℕ)
    (hpa : ∀ i, pa i = Nat.ofDigits b (List.ofFn (A i)))
    (hpc : ∀ j, pc j = Nat.ofDigits b (List.ofFn (fun i => B i j)).reverse)
    (hbound : ∀ i j, (List.ofFn (A i)).sum *
      maxCoeff (List.ofFn (fun k => B k j)).reverse < b)
    (hcheck : ∀ i j, (pa i * pc j / b ^ (n - 1)) % b % p =
      (1 : Matrix (Fin n) (Fin n) ℕ) i j % p) :
    (A.map (Nat.cast : ℕ → ZMod p)).det ≠ 0 := by
  have h := matrix_mul_eq_of_packed p b n A B 1 pa pc hpa hpc hbound hcheck
  have hm : (A.map (Nat.cast : ℕ → ZMod p)).det *
      (B.map (Nat.cast : ℕ → ZMod p)).det = 1 := by
    rw [← Matrix.det_mul, h]
    simp
  intro h0
  rw [h0, zero_mul] at hm
  exact zero_ne_one hm

end JonesRec.Ore.PackedNat
