import JonesRec.Recon.LaurentInterp

/-!
# The ℓ¹ mass of an integral Laurent polynomial, and support arithmetic

The CRT step of the pipeline recovers each coefficient `P_e` of the Jones polynomial from its residues
mod `p₁, …, p_r`.  To identify the lift with `P_e` it needs `|2 P_e| < ∏ pᵢ`, and to run Lagrange
uniqueness it needs a proved band `[lo, hi]` containing the support of `P`.  Both are obtained by pushing
crude bounds through the diagram computation; this file supplies the scalar algebra those bounds are made of.

* **ℓ¹ mass.**  `l1 P = Σ_e |P_e|` (`l1`), a natural number.  It is subadditive (`l1_add_le`),
  submultiplicative (`l1_mul_le`), hence `l1 (P ^ k) ≤ (l1 P) ^ k` (`l1_pow_le`); it is invariant under negation
  (`l1_neg`); a signed monomial `±T k` has mass `1` (`l1_C_mul_T`, `l1_T`, `l1_one`); and it bounds every
  coefficient (`natAbs_coeff_le_l1`, `abs_coeff_le_l1`).  For the product: write `(PQ)_m = Σ_{a+b=m} P_a Q_b`
  (`AddMonoidAlgebra.coeff_mul`), apply the triangle inequality (`Int.natAbs_sum_le`), swap the sums
  (`Finset.sum_comm`), and note that each pair `(a, b)` hits at most one `m` of the support
  (`Finset.sum_ite_eq`); the double sum then factors (`Finset.sum_mul_sum`).
* **Support arithmetic.**  With `SupportedIn P lo hi` from `LaurentInterp` (support ⊆ `Finset.Icc lo hi`):
  bands widen (`SupportedIn.mono'`), are closed under `+` and `-` (`SupportedIn.add'`, `SupportedIn.neg'`), add
  under products (`SupportedIn.mul'`, via Mathlib's `AddMonoidAlgebra.support_coeff_mul_subset`) and scale
  under powers (`SupportedIn.pow'`); `T k` sits in `[k, k]` (`supportedIn_T`) and `1` in `[0, 0]`
  (`supportedIn_one`).  The primes keep these names clear of any future general `SupportedIn.*` lemma in
  `LaurentInterp`.

Mathlib has no ℓ¹ norm on `AddMonoidAlgebra` or `LaurentPolynomial`; everything above is new, built from the
Mathlib lemmas named.  Nothing here mentions Temperley–Lieb diagrams or the Jones polynomial: the file imports
only `JonesRec.Recon.LaurentInterp`.

Headline results: `l1_mul_le`, `l1_add_le`, `l1_pow_le`, `abs_coeff_le_l1`, `SupportedIn.mul'`,
`SupportedIn.pow'`, `supportedIn_T`.
-/

namespace JonesRec.Recon
open LaurentPolynomial

/-- The ℓ¹ mass of an integral Laurent polynomial: the sum of the absolute values of its coefficients. -/
def l1 (P : ℤ[T;T⁻¹]) : ℕ := ∑ e ∈ P.coeff.support, (P.coeff e).natAbs

/-- `l1 P` may be summed over any finset containing the support. -/
theorem l1_eq_sum_of_subset (P : ℤ[T;T⁻¹]) {s : Finset ℤ} (hs : P.coeff.support ⊆ s) :
    l1 P = ∑ e ∈ s, (P.coeff e).natAbs := by
  refine Finset.sum_subset hs fun e _ he => ?_
  rw [Finsupp.notMem_support_iff.mp he, Int.natAbs_zero]

/-- Each coefficient is bounded by the ℓ¹ mass. -/
theorem natAbs_coeff_le_l1 (P : ℤ[T;T⁻¹]) (e : ℤ) : (P.coeff e).natAbs ≤ l1 P := by
  by_cases he : e ∈ P.coeff.support
  · exact Finset.single_le_sum (f := fun e => (P.coeff e).natAbs) (fun _ _ => Nat.zero_le _) he
  · rw [Finsupp.notMem_support_iff.mp he, Int.natAbs_zero]; exact Nat.zero_le _

/-- **Triangle inequality** for the ℓ¹ mass. -/
theorem l1_add_le (P Q : ℤ[T;T⁻¹]) : l1 (P + Q) ≤ l1 P + l1 Q := by
  classical
  have hs : (P + Q).coeff.support ⊆ P.coeff.support ∪ Q.coeff.support := by
    intro e he
    rw [Finsupp.mem_support_iff] at he
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    by_contra h
    push Not at h
    exact he (by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h.1, h.2, add_zero])
  rw [l1_eq_sum_of_subset _ hs, l1_eq_sum_of_subset P Finset.subset_union_left,
    l1_eq_sum_of_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact Int.natAbs_add_le _ _

/-- **Submultiplicativity** of the ℓ¹ mass: `l1 (P * Q) ≤ l1 P * l1 Q`. -/
theorem l1_mul_le (P Q : ℤ[T;T⁻¹]) : l1 (P * Q) ≤ l1 P * l1 Q := by
  classical
  have key : ∀ m, ((P * Q).coeff m).natAbs ≤ ∑ a ∈ P.coeff.support, ∑ b ∈ Q.coeff.support,
      if a + b = m then (P.coeff a).natAbs * (Q.coeff b).natAbs else 0 := by
    intro m
    rw [AddMonoidAlgebra.coeff_mul]
    refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    by_cases h : a + b = m <;> simp [h, Int.natAbs_mul]
  calc l1 (P * Q) ≤ ∑ m ∈ (P * Q).coeff.support, ∑ a ∈ P.coeff.support, ∑ b ∈ Q.coeff.support,
        (if a + b = m then (P.coeff a).natAbs * (Q.coeff b).natAbs else 0) :=
          Finset.sum_le_sum fun m _ => key m
    _ = ∑ a ∈ P.coeff.support, ∑ b ∈ Q.coeff.support, ∑ m ∈ (P * Q).coeff.support,
        (if a + b = m then (P.coeff a).natAbs * (Q.coeff b).natAbs else 0) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ ∑ a ∈ P.coeff.support, ∑ b ∈ Q.coeff.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [Finset.sum_ite_eq]
          split_ifs <;> simp
    _ = l1 P * l1 Q := by rw [l1, l1, Finset.sum_mul_sum]

/-- Support arithmetic: `supp P ⊆ [a, b]` and `supp Q ⊆ [c, d]` give `supp (P * Q) ⊆ [a + c, b + d]`. -/
theorem SupportedIn.mul' {P Q : ℤ[T;T⁻¹]} {a b c d : ℤ} (hP : SupportedIn P a b) (hQ : SupportedIn Q c d) :
    SupportedIn (P * Q) (a + c) (b + d) := by
  classical
  intro e he
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset P Q he)
  have := Finset.mem_Icc.mp (hP hx)
  have := Finset.mem_Icc.mp (hQ hy)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Widening the band. -/
theorem SupportedIn.mono' {P : ℤ[T;T⁻¹]} {lo hi lo' hi' : ℤ} (h : SupportedIn P lo hi) (hl : lo' ≤ lo)
    (hh : hi ≤ hi') : SupportedIn P lo' hi' := fun e he => by
  have := Finset.mem_Icc.mp (h he); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- The monomial `T k` is supported in `[k, k]`. -/
theorem supportedIn_T (k : ℤ) : SupportedIn (T k : ℤ[T;T⁻¹]) k k := fun e he => by
  rw [Finsupp.mem_support_iff, T_apply] at he
  split_ifs at he with h
  · exact Finset.mem_Icc.mpr ⟨h.le, h.ge⟩
  · exact absurd rfl he

/-- `supp P ⊆ [a, b]` gives `supp (P ^ k) ⊆ [k a, k b]`. -/
theorem SupportedIn.pow' {P : ℤ[T;T⁻¹]} {a b : ℤ} (hP : SupportedIn P a b) :
    ∀ k : ℕ, SupportedIn (P ^ k) (k * a) (k * b)
  | 0 => by simpa [← T_zero] using supportedIn_T 0
  | k + 1 => by
    rw [pow_succ]
    have := (SupportedIn.pow' hP k).mul' hP
    convert this using 1 <;> push_cast <;> ring

/-- `l1 (P ^ k) ≤ (l1 P) ^ k`. -/
theorem l1_pow_le (P : ℤ[T;T⁻¹]) : ∀ k : ℕ, l1 (P ^ k) ≤ l1 P ^ k
  | 0 => by
    rw [pow_zero, pow_zero, ← T_zero, l1_eq_sum_of_subset _ (s := {0}) (supportedIn_T 0 |>.trans (by simp))]
    simp
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (l1_mul_le _ _).trans (Nat.mul_le_mul_right _ (l1_pow_le P k))

/-- A signed monomial `±T k` has ℓ¹ mass `1`. -/
theorem l1_C_mul_T {ε : ℤ} (hε : |ε| = 1) (k : ℤ) : l1 (C ε * T k : ℤ[T;T⁻¹]) = 1 := by
  rw [l1_eq_sum_of_subset _ (support_C_mul_T ε k), Finset.sum_singleton, coeff_C_mul_T, if_pos rfl]
  have h := Int.natCast_natAbs ε
  rw [hε] at h
  exact_mod_cast h

/-- `T k` has ℓ¹ mass `1`. -/
theorem l1_T (k : ℤ) : l1 (T k : ℤ[T;T⁻¹]) = 1 := by
  simpa using l1_C_mul_T (ε := 1) (by simp) k

/-- `1` is supported in `[0, 0]` (stated with `ℕ`-casts, the shape the radius bounds use). -/
theorem supportedIn_one : SupportedIn (1 : ℤ[T;T⁻¹]) (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) := by
  simpa [← T_zero] using supportedIn_T 0

/-- `1` has ℓ¹ mass `1`. -/
theorem l1_one : l1 (1 : ℤ[T;T⁻¹]) = 1 := by simpa using l1_T 0

/-- A sum of two polynomials in the same band stays in that band. -/
theorem SupportedIn.add' {P Q : ℤ[T;T⁻¹]} {lo hi : ℤ} (hP : SupportedIn P lo hi) (hQ : SupportedIn Q lo hi) :
    SupportedIn (P + Q) lo hi := by
  classical
  intro e he
  by_cases h1 : e ∈ P.coeff.support
  · exact hP h1
  · by_cases h2 : e ∈ Q.coeff.support
    · exact hQ h2
    · exfalso; rw [Finsupp.mem_support_iff] at he; rw [Finsupp.notMem_support_iff] at h1 h2
      exact he (by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero])

/-- Negation preserves the band. -/
theorem SupportedIn.neg' {P : ℤ[T;T⁻¹]} {lo hi : ℤ} (hP : SupportedIn P lo hi) : SupportedIn (-P) lo hi := by
  intro e he
  refine hP ?_
  rw [Finsupp.mem_support_iff] at he ⊢
  intro h; exact he (by rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, h, neg_zero])

/-- Negation preserves the ℓ¹ mass. -/
theorem l1_neg (P : ℤ[T;T⁻¹]) : l1 (-P) = l1 P := by
  have hs : (-P).coeff.support = P.coeff.support := by
    ext e; simp [AddMonoidAlgebra.coeff_neg]
  rw [l1, l1, hs]
  exact Finset.sum_congr rfl fun e _ => by rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, Int.natAbs_neg]

/-- Each coefficient is bounded in absolute value by the ℓ¹ mass (integer form). -/
theorem abs_coeff_le_l1 (P : ℤ[T;T⁻¹]) (e : ℤ) : |P.coeff e| ≤ (l1 P : ℤ) := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_coeff_le_l1 P e

end JonesRec.Recon

#print axioms JonesRec.Recon.l1_add_le
#print axioms JonesRec.Recon.l1_mul_le
#print axioms JonesRec.Recon.l1_pow_le
#print axioms JonesRec.Recon.l1_neg
#print axioms JonesRec.Recon.l1_C_mul_T
#print axioms JonesRec.Recon.abs_coeff_le_l1
#print axioms JonesRec.Recon.SupportedIn.mul'
#print axioms JonesRec.Recon.SupportedIn.pow'
#print axioms JonesRec.Recon.SupportedIn.add'
#print axioms JonesRec.Recon.supportedIn_T
