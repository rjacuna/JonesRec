import JonesRec.Ore.Ann

/-! Nonzero common left multiples from bounded coefficient spaces.
This supplies finite-boundary-sum closure without presuming an annihilator
for the sum. -/
namespace JonesRec.Ore
open SkewPolynomial Multiplicative
variable {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F]

lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (p : ι → SkewPolynomial F) (j : ℕ) :
    (∑ i ∈ s, p i).coeff j = ∑ i ∈ s, (p i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, coeff_add, ih]

lemma coeff_scalar (c : F) (p : SkewPolynomial F) (j : ℕ) :
    (c • p).coeff j = c * p.coeff j := rfl

lemma exists_skew_relation {ι : Type*} [Fintype ι] (p : ι → SkewPolynomial F)
    (d : ℕ) (hp : ∀ i, OrdLT (p i) d) (hd : d < Fintype.card ι) :
    ∃ c : ι → F, (∃ i, c i ≠ 0) ∧ ∑ i, c i • p i = 0 := by
  classical
  let v : ι → Fin d → F := fun i j => (p i).coeff j.val
  have hn : ¬ LinearIndependent F v := by
    intro h
    have hh := h.fintype_card_le_finrank
    simp only [Module.finrank_pi, Fintype.card_fin] at hh
    omega
  obtain ⟨c, hc, hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨c, hi, SkewPolynomial.ext_iff.mpr ?_⟩
  intro j
  simp only [coeff_finset_sum, coeff_scalar, coeff_zero]
  by_cases hj : j < d
  · have h := congrFun hc ⟨j, hj⟩
    simpa [v] using h
  · simp [hp _ j (by omega)]

lemma scalar_mul_monomial (c : F) (k : ℕ) (p : SkewPolynomial F) :
    c • (monomial k 1 * p) = monomial k c * p := by
  apply SkewPolynomial.ext_iff.mpr
  intro j
  rw [coeff_scalar, coeff_monomial_mul, coeff_monomial_mul]
  split_ifs <;> simp

lemma coeff_sum_fin_monomial (d : ℕ) (c : Fin d → F) (i : Fin d) :
    (∑ j, monomial j.val (c j)).coeff i.val = c i := by
  classical
  rw [coeff_finset_sum, Finset.sum_eq_single i]
  · simp [coeff_monomial]
  · intro j _ hji
    rw [coeff_monomial, if_neg (fun h => hji (Fin.ext h))]
  · simp

/-- Both factors and the common multiple are nonzero. The construction uses
m+n+2 unknowns in an order-(m+n+1) coefficient space. -/
theorem exists_nonzero_common_left_multiple (P Q : SkewPolynomial F)
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ U V : SkewPolynomial F, U ≠ 0 ∧ V ≠ 0 ∧ U*P = V*Q := by
  classical
  obtain ⟨m, hm⟩ := exists_exactOrd hP
  obtain ⟨n, hn⟩ := exists_exactOrd hQ
  let fam : Fin (n+1) ⊕ Fin (m+1) → SkewPolynomial F :=
    Sum.elim (fun i => monomial i.val 1 * P) (fun i => monomial i.val 1 * Q)
  have hord : ∀ i, OrdLT (fam i) (m+n+1) := by
    intro i
    rcases i with i | i
    · exact ((ordLT_monomial (Nat.lt_succ_self i.val) (1:F)).mul hm.1).mono (by omega)
    · exact ((ordLT_monomial (Nat.lt_succ_self i.val) (1:F)).mul hn.1).mono (by omega)
  obtain ⟨c, hc, hsum⟩ := exists_skew_relation fam (m+n+1) hord (by simp; omega)
  let U : SkewPolynomial F := ∑ i : Fin (n+1), monomial i.val (c (.inl i))
  let W : SkewPolynomial F := ∑ i : Fin (m+1), monomial i.val (c (.inr i))
  have he : U*P + W*Q = 0 := by
    simpa only [Fintype.sum_sum_type, fam, Sum.elim_inl, Sum.elim_inr,
      scalar_mul_monomial, U, W, Finset.sum_mul] using hsum
  have hU : U ≠ 0 := by
    intro hu
    have hw : W = 0 := (mul_eq_zero.mp (by simpa [hu] using he)).resolve_right hQ
    obtain ⟨i, hi⟩ := hc
    rcases i with i | i
    · apply hi
      have hh := congrArg (fun z : SkewPolynomial F => z.coeff i.val) hu
      simpa only [U, coeff_sum_fin_monomial, coeff_zero] using hh
    · apply hi
      have hh := congrArg (fun z : SkewPolynomial F => z.coeff i.val) hw
      simpa only [W, coeff_sum_fin_monomial, coeff_zero] using hh
  have hW : W ≠ 0 := by
    intro hw
    have hu : U*P=0 := by simpa [hw] using he
    exact (mul_ne_zero hU hP) hu
  refine ⟨U, -W, hU, neg_ne_zero.mpr hW, ?_⟩
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left he

section ModuleClosure
variable {M : Type*} [AddCommGroup M] [Module (SkewPolynomial F) M]

/-- Finite families of annihilable elements have one common nonzero
annihilator. The statement applies over generating-variable coefficient
fields before specialization. -/
theorem exists_common_annihilator_finset {ι : Type*} (I : Finset ι) (f : ι → M)
    (hf : ∀ i ∈ I, ∃ P : SkewPolynomial F, P ≠ 0 ∧ P • f i = 0) :
    ∃ P : SkewPolynomial F, P ≠ 0 ∧ ∀ i ∈ I, P • f i = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨P, hP, hPf⟩ := hf i (by simp)
    obtain ⟨Q, hQ, hQf⟩ := ih (fun j hj => hf j (by simp [hj]))
    obtain ⟨U, V, hU, hV, he⟩ := exists_nonzero_common_left_multiple P Q hP hQ
    refine ⟨U*P, mul_ne_zero hU hP, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [mul_smul, hPf]
    · rw [he, mul_smul, hQf j hj, smul_zero]

/-- Closure under finite sums, proved by common left multiples rather than
assuming that the sum has a recurrence. -/
theorem exists_annihilator_finset_sum {ι : Type*} (I : Finset ι) (f : ι → M)
    (hf : ∀ i ∈ I, ∃ P : SkewPolynomial F, P ≠ 0 ∧ P • f i = 0) :
    ∃ P : SkewPolynomial F, P ≠ 0 ∧ P • (∑ i ∈ I, f i) = 0 := by
  obtain ⟨P, hP, hPf⟩ := exists_common_annihilator_finset I f hf
  exact ⟨P, hP, by simp only [Finset.smul_sum]; exact Finset.sum_eq_zero hPf⟩

/-- Homogenize an inhomogeneous relation once its lower-dimensional
boundary has been annihilated. Nonzeroness of the composed operator is proved. -/
theorem exists_annihilator_of_inhomogeneous (L : SkewPolynomial F) (hL : L ≠ 0)
    (f g : M) (hrel : L • f = g)
    (hg : ∃ P : SkewPolynomial F, P ≠ 0 ∧ P • g = 0) :
    ∃ T : SkewPolynomial F, T ≠ 0 ∧ T • f = 0 := by
  obtain ⟨P, hP, hPg⟩ := hg
  exact ⟨P*L, mul_ne_zero hP hL, by rw [mul_smul, hrel, hPg]⟩

end ModuleClosure

end JonesRec.Ore
#print axioms JonesRec.Ore.exists_nonzero_common_left_multiple

#print axioms JonesRec.Ore.exists_annihilator_finset_sum
#print axioms JonesRec.Ore.exists_annihilator_of_inhomogeneous
