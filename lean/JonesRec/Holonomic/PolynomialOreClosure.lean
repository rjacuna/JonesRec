import JonesRec.Holonomic.PolynomialOreAction
import JonesRec.Ore.BoundedClearedRelations

/-! Nonzero common left multiples and closure on full sequences, with
polynomial coefficients throughout. No poles or exceptional indices occur. -/
namespace JonesRec.Holonomic.PolynomialOreAction
open SkewPolynomial Multiplicative JonesRec.Ore
variable {K : Type*} [Field K] {q : K}

lemma polynomial_mul_ne_zero {P Q : Op q} (hP : P ≠ 0) (hQ : Q ≠ 0) : P*Q ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_exactOrd hP
  obtain ⟨n, hn⟩ := exists_exactOrd hQ
  intro h
  have hc := congrArg (fun z : Op q => z.coeff (m+n)) h
  rw [coeff_mul_top hm.1 hn.1, coeff_zero] at hc
  have hs : (ofAdd m • Q.coeff n : QPolynomial K q) ≠ 0 := by
    rw [QPolynomial.smul_def]
    exact (QPolynomial.shiftAut q ^ m).map_ne_zero_iff.mpr hn.2
  exact (mul_ne_zero hm.2 hs) hc

lemma coefficient_sum {ι : Type*} (s : Finset ι) (p : ι → Op q) (j : ℕ) :
    (∑ i ∈ s, p i).coeff j = ∑ i ∈ s, (p i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, coeff_add, ih]
lemma coefficient_scalar (c : QPolynomial K q) (p : Op q) (j : ℕ) :
    (c • p).coeff j = c * p.coeff j := rfl

lemma exists_polynomial_skew_relation {ι : Type*} [Fintype ι]
    (p : ι → Op q) (d : ℕ) (hp : ∀ i, OrdLT (p i) d) (hd : d < Fintype.card ι) :
    ∃ c : ι → QPolynomial K q, (∃ i, c i ≠ 0) ∧ ∑ i, c i • p i = 0 := by
  classical
  let A : Matrix (Fin d) ι (Polynomial K) := fun j i => (QPolynomial.ofPoly q).symm ((p i).coeff j.val)
  let w := (Finset.univ : Finset (Fin d × ι)).sup (fun ij => (A ij.1 ij.2).natDegree)
  obtain ⟨c, hc, _, hrel⟩ := exists_bounded_kernel_of_card
    (algebraMap (Polynomial K) (RatFunc K)) (RatFunc.algebraMap_injective K) A
    (by simpa using hd) w (fun j i => Finset.le_sup (f := fun ij => (A ij.1 ij.2).natDegree) (Finset.mem_univ (j,i)))
  refine ⟨fun i => QPolynomial.ofPoly q (c i), ?_, SkewPolynomial.ext_iff.mpr ?_⟩
  · obtain ⟨i, hi⟩ := hc
    exact ⟨i, (QPolynomial.ofPoly q).map_ne_zero_iff.mpr hi⟩
  · intro j
    simp only [coefficient_sum, coefficient_scalar, coeff_zero]
    by_cases hj : j < d
    · have hh := congrArg (QPolynomial.ofPoly q) (hrel ⟨j,hj⟩)
      simpa only [map_sum, map_mul, A, RingEquiv.apply_symm_apply, map_zero, mul_comm] using hh
    · simp [hp _ j (by omega)]

lemma scalar_monomial_mul (c : QPolynomial K q) (k : ℕ) (p : Op q) :
    c • (monomial k 1 * p) = monomial k c * p := by
  apply SkewPolynomial.ext_iff.mpr
  intro j
  rw [coefficient_scalar, coeff_monomial_mul, coeff_monomial_mul]
  split_ifs <;> simp
lemma coefficient_sum_fin_monomial (d : ℕ) (c : Fin d → QPolynomial K q) (i : Fin d) :
    (∑ j, monomial j.val (c j)).coeff i.val = c i := by
  classical
  rw [coefficient_sum, Finset.sum_eq_single i]
  · simp [coeff_monomial]
  · intro j _ hji
    rw [coeff_monomial, if_neg (fun h => hji (Fin.ext h))]
  · simp

theorem exists_common_left_multiple (P Q : Op q) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ U V : Op q, U ≠ 0 ∧ V ≠ 0 ∧ U*P = V*Q := by
  classical
  obtain ⟨m, hm⟩ := exists_exactOrd hP
  obtain ⟨n, hn⟩ := exists_exactOrd hQ
  let fam : Fin (n+1) ⊕ Fin (m+1) → Op q :=
    Sum.elim (fun i => monomial i.val 1 * P) (fun i => monomial i.val 1 * Q)
  have hord : ∀ i, OrdLT (fam i) (m+n+1) := by
    intro i
    rcases i with i | i
    · exact ((ordLT_monomial (Nat.lt_succ_self i.val) (1:QPolynomial K q)).mul hm.1).mono (by omega)
    · exact ((ordLT_monomial (Nat.lt_succ_self i.val) (1:QPolynomial K q)).mul hn.1).mono (by omega)
  obtain ⟨c, hc, hsum⟩ := exists_polynomial_skew_relation fam (m+n+1) hord (by simp; omega)
  let U : Op q := ∑ i : Fin (n+1), monomial i.val (c (.inl i))
  let W : Op q := ∑ i : Fin (m+1), monomial i.val (c (.inr i))
  have he : U*P + W*Q = 0 := by
    simpa only [Fintype.sum_sum_type, fam, Sum.elim_inl, Sum.elim_inr,
      scalar_monomial_mul, U, W, Finset.sum_mul] using hsum
  have hU : U ≠ 0 := by
    intro hu
    have hw : W = 0 := by
      by_contra hw
      exact polynomial_mul_ne_zero hw hQ (by simpa [hu] using he)
    obtain ⟨i, hi⟩ := hc
    rcases i with i | i
    · apply hi
      have hh := congrArg (fun z : Op q => z.coeff i.val) hu
      simpa only [U, coefficient_sum_fin_monomial, coeff_zero] using hh
    · apply hi
      have hh := congrArg (fun z : Op q => z.coeff i.val) hw
      simpa only [W, coefficient_sum_fin_monomial, coeff_zero] using hh
  have hW : W ≠ 0 := by
    intro hw
    exact polynomial_mul_ne_zero hU hP (by simpa [hw] using he)
  refine ⟨U, -W, hU, neg_ne_zero.mpr hW, ?_⟩
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left he

/-- Exact annihilation of a full sequence by a nonzero polynomial operator. -/
def HasRecurrence (q : K) (hq : q ≠ 0) (f : ℕ → K) : Prop :=
  ∃ P : Op q, P ≠ 0 ∧ act q hq P f = 0

/-- A finite family admits a common operator that annihilates every member
at every index, including zeros of the coefficient polynomials. -/
theorem exists_common_annihilator {ι : Type*} (q : K) (hq : q ≠ 0)
    (I : Finset ι) (f : ι → ℕ → K) (hf : ∀ i ∈ I, HasRecurrence q hq (f i)) :
    ∃ P : Op q, P ≠ 0 ∧ ∀ i ∈ I, act q hq P (f i) = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨P, hP, hPf⟩ := hf i (by simp)
    obtain ⟨Q, hQ, hQf⟩ := ih (fun j hj => hf j (by simp [hj]))
    obtain ⟨U, V, hU, hV, he⟩ := exists_common_left_multiple P Q hP hQ
    refine ⟨U*P, polynomial_mul_ne_zero hU hP, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [act_mul, hPf, map_zero]
    · rw [he, act_mul, hQf j hj, map_zero]

theorem hasRecurrence_sum {ι : Type*} (q : K) (hq : q ≠ 0)
    (I : Finset ι) (f : ι → ℕ → K) (hf : ∀ i ∈ I, HasRecurrence q hq (f i)) :
    HasRecurrence q hq (∑ i ∈ I, f i) := by
  obtain ⟨P, hP, hPf⟩ := exists_common_annihilator q hq I f hf
  exact ⟨P, hP, by rw [map_sum]; exact Finset.sum_eq_zero hPf⟩

theorem hasRecurrence_of_inhomogeneous (q : K) (hq : q ≠ 0)
    (L : Op q) (hL : L ≠ 0) (f g : ℕ → K)
    (hrel : act q hq L f = g) (hg : HasRecurrence q hq g) :
    HasRecurrence q hq f := by
  obtain ⟨P, hP, hPg⟩ := hg
  exact ⟨P*L, polynomial_mul_ne_zero hP hL, by rw [act_mul, hrel, hPg]⟩

noncomputable def ofCoefficients (q : K) {d : ℕ} (c : Fin d → Polynomial K) : Op q :=
  ∑ i, monomial i.val (QPolynomial.ofPoly q (c i))

theorem ofCoefficients_ne_zero (q : K) {d : ℕ} (c : Fin d → Polynomial K)
    (hc : ∃ i, c i ≠ 0) : ofCoefficients q c ≠ 0 := by
  obtain ⟨i, hi⟩ := hc
  intro h
  have hh := congrArg (fun z : Op q => z.coeff i.val) h
  rw [ofCoefficients, coefficient_sum_fin_monomial, coeff_zero] at hh
  exact hi ((QPolynomial.ofPoly q).map_eq_zero_iff.mp hh)

theorem act_ofCoefficients (q : K) (hq : q ≠ 0) {d : ℕ}
    (c : Fin d → Polynomial K) (f : ℕ → K) (n : ℕ) :
    act q hq (ofCoefficients q c) f n =
      ∑ i, (c i).eval (q^n) * f (n+i.val) := by
  simp only [ofCoefficients, map_sum]
  let ev : AddMonoid.End (ℕ → K) →+ K :=
    { toFun := fun z => z f n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ i, act q hq (monomial i.val (QPolynomial.ofPoly q (c i)))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact act_monomial q hq i.val (QPolynomial.ofPoly q (c i)) f n

theorem hasRecurrence_of_coefficients (q : K) (hq : q ≠ 0) {d : ℕ}
    (c : Fin d → Polynomial K) (hc : ∃ i, c i ≠ 0) (f : ℕ → K)
    (hrec : ∀ n, ∑ i, (c i).eval (q^n) * f (n+i.val) = 0) :
    HasRecurrence q hq f := by
  refine ⟨ofCoefficients q c, ofCoefficients_ne_zero q c hc, ?_⟩
  funext n
  exact (act_ofCoefficients q hq c f n).trans (hrec n)

end JonesRec.Holonomic.PolynomialOreAction
#print axioms JonesRec.Holonomic.PolynomialOreAction.exists_common_left_multiple

#print axioms JonesRec.Holonomic.PolynomialOreAction.hasRecurrence_sum
#print axioms JonesRec.Holonomic.PolynomialOreAction.hasRecurrence_of_inhomogeneous
