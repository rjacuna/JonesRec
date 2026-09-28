import JonesRec.Engine.SixJPoly

/-!
# Orthogonality of the 6j table (layer-4 fact (O)), part 1

The rows of the table satisfy `T M = M X` (`T_M_eq_M_X`): `M[i, k] = S(amin + i, amin + k)` is Racah's sum,
`X = diag(x(b))` the Casimir eigenvalues, `T` the tridiagonal matrix of the three-term recurrence.  `M` is
symmetric (`racS_symm`), which turns the row recurrence into the column recurrence.  The abstract lemmas
`diagonal_of_comm` (a matrix commuting with a diagonal matrix of distinct entries is diagonal) and
`scalar_of_comm_tridiag` (a diagonal matrix commuting with an irreducible tridiagonal matrix is scalar) are what
make `V² = λ 1` for `V = M D_W` once `T` is symmetrised by the weights (part 2).
-/

namespace JonesRec
namespace Table

open QSeries Matrix

variable {K : Type*} [Field K]

/-! ### Racah's sum is symmetric, and vanishes above the last row -/

theorem racF_symm (v : K) (n p a b k : ℕ) : racF v n p a b k = racF v n p b a k := by
  unfold racF
  rw [show (p : ℤ) + b + a = p + a + b by ring, show (n : ℤ) + b + a = n + a + b by ring]
  ring

theorem racS_symm (v : K) (n p a b : ℕ) : racS v n p a b = racS v n p b a := by
  unfold racS; exact Finset.sum_congr rfl fun k _ => racF_symm v n p a b k

theorem racF_above (v : K) {n p a b k : ℕ} (h : n < a ∨ p < a) : racF v n p a b k = 0 := by
  unfold racF
  rcases h with h | h
  · rcases le_or_gt (p + a) k with hk | hk
    · rw [rf_of_neg v (show (n : ℤ) + p - k < 0 by omega)]; ring
    · rw [rf_of_neg v (show (k : ℤ) - (p + a) < 0 by omega)]; ring
  · rcases le_or_gt (n + a) k with hk | hk
    · rw [rf_of_neg v (show (n : ℤ) + p - k < 0 by omega)]; ring
    · rw [rf_of_neg v (show (k : ℤ) - (n + a) < 0 by omega)]; ring

theorem racS_above (v : K) {n p a b : ℕ} (h : n < a ∨ p < a) : racS v n p a b = 0 := by
  unfold racS; exact Finset.sum_eq_zero fun k _ => racF_above v h

/-! ### The Casimir eigenvalues are distinct -/

/-- `v^{2s} = v^{2t}` with `t < s` says `[s - t] = 0`. -/
theorem sq_pow_eq_imp {v : K} {L : ℕ} (hv : v ≠ 0) (hg : Generic v L) {s t : ℕ} (hst : t < s) (hL : s - t ≤ L)
    (h : v ^ (2 * s) = v ^ (2 * t)) : False := by
  have hq := sq_sub_one_ne hv (hg (s - t) (by omega) hL)
  apply hq
  have e : (v ^ (s - t)) ^ 2 * v ^ (2 * t) = v ^ (2 * s) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [h] at e
  have ht : v ^ (2 * t) ≠ 0 := pow_ne_zero _ hv
  have : (v ^ (s - t)) ^ 2 = 1 := by
    have := mul_right_cancel₀ ht (e.trans (one_mul _).symm)
    exact this
  rw [this, sub_self]

/-- `x(b) - x(b') = (z - z') (1 - 1/(z z'))` with `z = v^{2b+1}`: nonzero when `[b - b'] ≠ 0` and `[b + b' + 1] ≠ 0`. -/
theorem racX_ne {v : K} {L : ℕ} (hv : v ≠ 0) (hg : Generic v L) {b b' : ℕ} (hne : b ≠ b') (hL : b + b' + 1 ≤ L) :
    racX v (v ^ b) ≠ racX v (v ^ b') := by
  unfold racX
  intro h
  have hz0 : v * (v ^ b) ^ 2 ≠ 0 := mul_ne_zero hv (pow_ne_zero _ (pow_ne_zero _ hv))
  have hz0' : v * (v ^ b') ^ 2 ≠ 0 := mul_ne_zero hv (pow_ne_zero _ (pow_ne_zero _ hv))
  have hfac : (v * (v ^ b) ^ 2 - v * (v ^ b') ^ 2) * (v * (v ^ b) ^ 2 * (v * (v ^ b') ^ 2) - 1) = 0 := by
    have : v * (v ^ b) ^ 2 * (v * (v ^ b') ^ 2)
        * (v * (v ^ b) ^ 2 + (v * (v ^ b) ^ 2)⁻¹ - (v * (v ^ b') ^ 2 + (v * (v ^ b') ^ 2)⁻¹))
        = (v * (v ^ b) ^ 2 - v * (v ^ b') ^ 2) * (v * (v ^ b) ^ 2 * (v * (v ^ b') ^ 2) - 1) := by
      field_simp; ring
    rw [← this, h, sub_self, mul_zero]
  rcases mul_eq_zero.1 hfac with h1 | h1
  · have h2 : v ^ (2 * b) = v ^ (2 * b') := by
      have := sub_eq_zero.1 h1
      rw [← pow_mul, ← pow_mul] at this
      exact mul_left_cancel₀ hv (by rw [mul_comm 2 b, mul_comm 2 b']; exact this)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact sq_pow_eq_imp hv hg hlt (by omega) h2.symm
    · exact sq_pow_eq_imp hv hg hlt (by omega) h2
  · have hq := sq_sub_one_ne hv (hg (b + b' + 1) (by omega) hL)
    apply hq
    have : (v ^ (b + b' + 1)) ^ 2 = v * (v ^ b) ^ 2 * (v * (v ^ b') ^ 2) := by ring
    rw [this]; linear_combination h1

/-! ### Two matrix lemmas -/

variable {d : ℕ}

/-- A matrix commuting with a diagonal matrix of distinct entries is diagonal. -/
theorem diagonal_of_comm (Y : Matrix (Fin d) (Fin d) K) (x : Fin d → K) (hx : Function.Injective x)
    (h : Y * diagonal x = diagonal x * Y) : ∀ i k, i ≠ k → Y i k = 0 := by
  intro i k hik
  have := congrFun (congrFun h i) k
  rw [mul_diagonal, diagonal_mul] at this
  have hx' : x k - x i ≠ 0 := sub_ne_zero.2 fun e => hik (hx e).symm
  have : Y i k * (x k - x i) = 0 := by linear_combination this
  exact (mul_eq_zero.1 this).resolve_right hx'

/-- A diagonal matrix commuting with a tridiagonal matrix whose superdiagonal is nonzero is scalar. -/
theorem scalar_of_comm_tridiag (y : Fin d → K) (T : Matrix (Fin d) (Fin d) K)
    (hT : ∀ i k : Fin d, k.val = i.val + 1 → T i k ≠ 0) (h : diagonal y * T = T * diagonal y) :
    ∀ i k : Fin d, y i = y k := by
  have step : ∀ i k : Fin d, k.val = i.val + 1 → y i = y k := by
    intro i k hik
    have := congrFun (congrFun h i) k
    rw [diagonal_mul, mul_diagonal] at this
    have h2 : (y i - y k) * T i k = 0 := by linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (hT i k hik))
  have chain : ∀ m : ℕ, ∀ i : Fin d, ∀ hm : i.val + m < d, y i = y ⟨i.val + m, hm⟩ := by
    intro m
    induction m with
    | zero => intro i hm; congr 1
    | succ m ih =>
      intro i hm
      rw [ih i (by omega)]
      exact step ⟨i.val + m, by omega⟩ ⟨i.val + (m + 1), hm⟩ (by show i.val + (m + 1) = i.val + m + 1; ring)
  intro i k
  rcases le_or_gt i.val k.val with hik | hik
  · rw [chain (k.val - i.val) i (by omega)]
    congr 1; exact Fin.ext (by show i.val + (k.val - i.val) = k.val; omega)
  · rw [chain (i.val - k.val) k (by omega)]
    congr 1; exact Fin.ext (by show i.val = k.val + (i.val - k.val); omega)

/-! ### The table as matrices: `M`, `X`, `T`, and the row recurrence `T M = M X` -/

section Matrices

variable (v N P : K) (n p amin : ℕ) {d : ℕ}

/-- `M[i, k] = S(amin + i, amin + k)`. -/
noncomputable def Mmat : Matrix (Fin d) (Fin d) K := of fun i k => racS v n p (amin + i) (amin + k)

/-- `X = diag(x(amin + k))`. -/
noncomputable def xvec : Fin d → K := fun k => racX v (v ^ (amin + k))

/-- The tridiagonal matrix of the row recurrence: `α` above, `β` on, `γ` below the diagonal. -/
noncomputable def Tmat : Matrix (Fin d) (Fin d) K := of fun i k =>
  if k.val = i.val + 1 then alC v N P (amin + i) else if k = i then beC v N P (amin + i)
  else if k.val + 1 = i.val then gaC v N P (amin + i) else 0

theorem Mmat_symm : (Mmat v n p amin (d := d)).transpose = Mmat v n p amin := by
  ext i k; simp only [transpose_apply, Mmat, of_apply]; exact racS_symm v n p _ _

/-- The row recurrence at the level of `ℕ`-indexed rows, with the boundary rows handled: the `γ` term is present
only above the first row, and the `α` term at the last row multiplies the vanishing row `m + 1`. -/
theorem rowrec {A : K} {L : ℕ} (hA : A ≠ 0) (hg : Generic (A ^ 2) L)
    (hamin : amin = n - p ∨ amin = p - n) (hlo1 : n ≤ p + amin) (hlo2 : p ≤ n + amin) (hL : 5 * (n + p) + 8 ≤ L)
    {a b : ℕ} (ha1 : amin ≤ a) (ha2 : a ≤ min n p) (hb : b ≤ min n p) :
    racX (A ^ 2) ((A ^ 2) ^ b) * racS (A ^ 2) n p a b
      = alC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) a * racS (A ^ 2) n p (a + 1) b
        + beC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) a * racS (A ^ 2) n p a b
        + (if amin < a then gaC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) a * racS (A ^ 2) n p (a - 1) b else 0) := by
  have hv : (A ^ 2 : K) ≠ 0 := pow_ne_zero _ hA
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0
    have hnp : n = p := by omega
    subst hnp
    simp only [alC, beC, if_true, if_neg (Nat.lt_irrefl _), add_zero]
    have := racah_rec0 hv hg (n := n) (b := b) (by omega) (by omega)
    simpa using this
  · simp only [alC, beC, gaC, if_neg (by omega : a ≠ 0)]
    have h := racah_rec hv hg (n := n) (p := p) (a := a) (b := b) h0 (by omega)
    split_ifs with hlt
    · exact h
    · have hae : a = amin := by omega
      subst hae
      rw [racS_below (a := a - 1) (by omega)] at h
      simpa using h

/-- **`T M = M X`**: the row recurrence as a matrix identity. -/
theorem T_M_eq_M_X {A : K} {L : ℕ} (hA : A ≠ 0) (hg : Generic (A ^ 2) L)
    (hamin : amin = n - p ∨ amin = p - n) (hlo1 : n ≤ p + amin) (hlo2 : p ≤ n + amin) (hL : 5 * (n + p) + 8 ≤ L)
    (hd : amin + d = min n p + 1) :
    Tmat (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) amin (d := d) * Mmat (A ^ 2) n p amin
      = Mmat (A ^ 2) n p amin * diagonal (xvec (A ^ 2) amin) := by
  ext i k
  rw [mul_diagonal, mul_apply]
  simp only [Tmat, Mmat, xvec, of_apply]
  -- the three-term sum
  have hsplit : ∀ i' : Fin d,
      (if i'.val = i.val + 1 then alC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) (amin + i)
        else if i' = i then beC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) (amin + i)
        else if i'.val + 1 = i.val then gaC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) (amin + i) else 0)
        * racS (A ^ 2) n p (amin + i') (amin + k)
      = (if i'.val = i.val + 1 then alC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) (amin + i)
          * racS (A ^ 2) n p (amin + i + 1) (amin + k) else 0)
        + (if i' = i then beC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) (amin + i) * racS (A ^ 2) n p (amin + i) (amin + k)
          else 0)
        + (if i'.val + 1 = i.val then gaC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) (amin + i)
          * racS (A ^ 2) n p (amin + i - 1) (amin + k) else 0) := by
    intro i'
    by_cases h1 : i'.val = i.val + 1
    · rw [if_pos h1, if_pos h1, if_neg (by omega), if_neg (by omega), show amin + i' = amin + i + 1 by omega]; ring
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : i' = i
      · subst h2; rw [if_pos rfl, if_pos rfl, if_neg (by omega)]; ring
      · rw [if_neg h2, if_neg h2]
        by_cases h3 : i'.val + 1 = i.val
        · rw [if_pos h3, if_pos h3, show amin + i' = amin + i - 1 by omega]; ring
        · rw [if_neg h3, if_neg h3]; ring
  simp only [hsplit, Finset.sum_add_distrib]
  -- each of the three sums is a single term or nothing
  have s1 : ∑ i' : Fin d, (if i'.val = i.val + 1 then alC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) (amin + i)
      * racS (A ^ 2) n p (amin + i + 1) (amin + k) else 0)
      = alC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) (amin + i) * racS (A ^ 2) n p (amin + i + 1) (amin + k) := by
    by_cases hi : i.val + 1 < d
    · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
      · simp
      · intro i' _ hne; rw [if_neg (fun h => hne (Fin.ext h))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero (fun i' _ => if_neg (by omega))]
      rw [racS_above (A ^ 2) (a := amin + i + 1) (by omega), mul_zero]
  have s2 : ∑ i' : Fin d, (if i' = i then beC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) (amin + i)
      * racS (A ^ 2) n p (amin + i) (amin + k) else 0)
      = beC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) (amin + i) * racS (A ^ 2) n p (amin + i) (amin + k) := by
    rw [Finset.sum_ite_eq' Finset.univ i]; simp
  have s3 : ∑ i' : Fin d, (if i'.val + 1 = i.val then gaC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) (amin + i)
      * racS (A ^ 2) n p (amin + i - 1) (amin + k) else 0)
      = if amin < amin + i then gaC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) (amin + i)
          * racS (A ^ 2) n p (amin + i - 1) (amin + k) else 0 := by
    by_cases hi : 0 < i.val
    · rw [if_pos (by omega), Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · rw [if_pos (by show i.val - 1 + 1 = i.val; omega)]
      · intro i' _ hne; rw [if_neg (fun h => hne (Fin.ext (by show i'.val = i.val - 1; omega)))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg (by omega), Finset.sum_eq_zero (fun i' _ => if_neg (by omega))]
  rw [s1, s2, s3]
  have := rowrec n p amin hA hg hamin hlo1 hlo2 hL (a := amin + i) (b := amin + k) (by omega) (by omega) (by omega)
  rw [← this, mul_comm]

end Matrices

end Table
end JonesRec

#print axioms JonesRec.Table.T_M_eq_M_X

#print axioms JonesRec.Table.racX_ne
#print axioms JonesRec.Table.racS_symm
#print axioms JonesRec.Table.racS_above
#print axioms JonesRec.Table.diagonal_of_comm
#print axioms JonesRec.Table.scalar_of_comm_tridiag
