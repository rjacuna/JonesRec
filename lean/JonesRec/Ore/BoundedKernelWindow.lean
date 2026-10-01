import JonesRec.Ore.RecurrenceBounds
import JonesRec.Ore.SingularWindow
import JonesRec.Ore.BoundedKernelRank

/-! From bivariate polynomial degree bounds to a certified zero-window bound.

Convention: in `R[X][X]`, the OUTER variable denotes q and the INNER variable
denotes Q. Thus outer `natDegree` is exactly the q-degree controlled by the
polynomial minor theorems, taking `R[Q]` as their coefficient ring.
-/
namespace JonesRec.Ore
open Polynomial
noncomputable section

/-- Substitute inner Q by q^n, retaining outer q as the polynomial variable. -/
def specializeQ {R : Type*} [CommRing R] (n : ℕ) : R[X][X] →+* R[X] :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C (X ^ n)) X

theorem specializeQ_expansion {R : Type*} [CommRing R] (p : R[X][X]) (n : ℕ) :
    specializeQ n p = ∑ i ∈ p.support, ∑ j ∈ (p.coeff i).support,
      monomial (i + n * j) ((p.coeff i).coeff j) := by
  simp only [specializeQ, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def,
    Finset.sum_mul, ← C_mul_X_pow_eq_monomial]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, ← pow_mul, ← pow_add, Nat.add_comm]

/-- The leading coefficient cannot disappear under Q=q^n once n exceeds
its q-degree. This derives regularity algebraically; it is not a hypothesis. -/
theorem specializeQ_ne_zero {R : Type*} [CommRing R]
    (p : R[X][X]) (hp : p ≠ 0) (n : ℕ) (hn : p.natDegree < n) :
    specializeQ n p ≠ 0 := by
  let a := p.natDegree
  let b := (p.coeff a).natDegree
  have ha : p.coeff a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hb : (p.coeff a).coeff b ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha
  have ham : a ∈ p.support := Polynomial.mem_support_iff.mpr ha
  have hbm : b ∈ (p.coeff a).support := Polynomial.mem_support_iff.mpr hb
  have hcoeff : (specializeQ n p).coeff (a + n * b) = (p.coeff a).coeff b := by
    rw [specializeQ_expansion, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single a]
    · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single b]
      · simp
      · intro j _ hj
        rw [Polynomial.coeff_monomial, if_neg]
        intro he
        exact hj (congrArg Prod.snd
          (window_exponent_injective (u := (a,j)) (v := (a,b)) hn hn he))
      · exact fun h => (h hbm).elim
    · intro i hi hia
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j _
      rw [Polynomial.coeff_monomial, if_neg]
      intro he
      exact hia (congrArg Prod.fst (window_exponent_injective
        (u := (i,j)) (v := (a,b))
        (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i hi) hn) hn he))
    · exact fun h => (h ham).elim
  intro hz
  exact hb (by simpa [hz] using hcoeff.symm)

/-- Symbolic evaluation in the fraction field ℚ(q). -/
def specializeQRat (n : ℕ) : ℚ[X][X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (specializeQ n)

theorem specializeQRat_ne_zero (p : ℚ[X][X]) (hp : p ≠ 0)
    (n : ℕ) (hn : p.natDegree < n) : specializeQRat n p ≠ 0 :=
  RatFunc.algebraMap_ne_zero (specializeQ_ne_zero p hp n hn)

/-- Polynomial bounds supplied by quantitative elimination. This assertion
contains no assumption about regularity after specialization or about zeros
of the sequence: regularity is a consequence proved below. -/
def HasPolynomialRecurrenceBounds (u : ℕ → RatFunc ℚ) (onset B d : ℕ) : Prop :=
  ∃ r ≤ d, ∃ a : ℕ → ℚ[X][X], a r ≠ 0 ∧ (a r).natDegree ≤ B ∧
    (∀ n, onset ≤ n →
      ∑ i ∈ Finset.range (r + 1), specializeQRat n (a i) * u (n + i) = 0)

/-- The nonzero leading coefficient and its q-degree imply the regularity
condition in the generic propagation theorem, without computing its roots. -/
theorem hasRecurrenceBounds_of_polynomial_bounds
    {u : ℕ → RatFunc ℚ} {onset B d : ℕ}
    (h : HasPolynomialRecurrenceBounds u onset B d) :
    HasRecurrenceBounds u onset B d := by
  obtain ⟨r, hr, a, ha, hdeg, hrec⟩ := h
  refine ⟨r, hr, fun i n => specializeQRat n (a i), hrec, ?_⟩
  intro n hn
  exact specializeQRat_ne_zero (a r) ha n (lt_of_le_of_lt hdeg hn)

/-- A sufficient finite test using only the proved polynomial degree/order
bounds. The actual polynomial recurrence is existential, not executable input. -/
theorem zero_of_polynomial_recurrence_bounds
    {u : ℕ → RatFunc ℚ} {onset B d : ℕ}
    (h : HasPolynomialRecurrenceBounds u onset B d)
    (hw : ∀ n < max onset (B + 1) + d, u n = 0) : ∀ n, u n = 0 :=
  zero_of_recurrence_bounds (hasRecurrenceBounds_of_polynomial_bounds h) hw

/-- Connect the bounded-minor construction to sequence semantics. The matrix
adapter proves `hinterpret`: polynomial relations between its columns give
relations between shifted sequence values. The rank test supplies a nonzero
leading coefficient and its degree bound; specialization regularity is then
derived, never assumed. No pivot selection or scalar recurrence is an input. -/
theorem hasRecurrenceBounds_of_matrix_rank
    {K α : Type*} [Field K] [Fintype α] (d onset w : ℕ)
    (f : ℚ[X][X] →+* K) (hf : Function.Injective f)
    (A : Matrix α (Fin d) ℚ[X][X]) (b : α → ℚ[X][X])
    (hrank : Module.finrank K (Submodule.span K
        (Set.range (fun j i => f (A i j)))) =
      Module.finrank K (Submodule.span K
        (insert (fun i => f (b i)) (Set.range (fun j i => f (A i j))))))
    (hA : ∀ i j, (A i j).natDegree ≤ w) (hb : ∀ i, (b i).natDegree ≤ w)
    (u : ℕ → RatFunc ℚ)
    (hinterpret : ∀ (p : ℚ[X][X]) (c : Fin d → ℚ[X][X]),
      (∀ i, p * b i + ∑ j, A i j * c j = 0) →
      ∀ n, onset ≤ n → specializeQRat n p * u (n + d) +
        ∑ j, specializeQRat n (c j) * u (n + j.val) = 0) :
    HasRecurrenceBounds u onset (d * w) d := by
  classical
  obtain ⟨p, c, hp, hpd, _, hrel⟩ :=
    exists_bounded_relation_of_rank f hf A b hrank w hA hb
  apply hasRecurrenceBounds_of_polynomial_bounds
  let a : ℕ → ℚ[X][X] := fun i => if hi : i < d then c ⟨i, hi⟩ else p
  refine ⟨d, le_rfl, a, ?_, ?_, ?_⟩
  · simpa [a] using hp
  · simpa [a] using hpd
  · intro n hn
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
    have h := hinterpret p c hrel n hn
    simpa [a, add_comm] using h

end
end JonesRec.Ore
