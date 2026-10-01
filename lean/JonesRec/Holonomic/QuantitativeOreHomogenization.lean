import JonesRec.Holonomic.QuantitativeGeneratingSpecialization
import JonesRec.Holonomic.PolynomialOreClosure

/-! Explicit E-order and Q-degree budgets for Ore multiplication and
homogenization. These are separate from distinguished-base numerator heights. -/
namespace JonesRec.Holonomic.PolynomialOreAction
open Polynomial SkewPolynomial Multiplicative QPolynomial JonesRec.Ore
variable {K : Type*} [Field K] {q : K}
noncomputable section

def CoeffQBound (P : Op q) (D : ℕ) : Prop :=
  ∀ j, ((QPolynomial.ofPoly q).symm (P.coeff j)).natDegree ≤ D

lemma shiftAut_natDegree_le (q : K) (p : QPolynomial K q) :
    ((QPolynomial.ofPoly q).symm (QPolynomial.shiftAut q p)).natDegree ≤
      ((QPolynomial.ofPoly q).symm p).natDegree := by
  by_cases hq : q = 0
  · simp only [QPolynomial.shiftAut,dif_pos hq,RingEquiv.refl_apply]
    exact le_rfl
  · simp only [QPolynomial.shiftAut,dif_neg hq,RingEquiv.trans_apply,
      RingEquiv.symm_apply_apply,JonesRec.Ore.polyShift_apply]
    exact natDegree_comp_le.trans (by
      have hh : (Polynomial.C q*Polynomial.X : K[X]).natDegree ≤ 1 := natDegree_C_mul_le _ _ |>.trans natDegree_X_le
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left
        (((QPolynomial.ofPoly q).symm p).natDegree) hh)

lemma smul_natDegree_le (q : K) (n : ℕ) (p : QPolynomial K q) :
    ((QPolynomial.ofPoly q).symm (ofAdd n • p)).natDegree ≤
      ((QPolynomial.ofPoly q).symm p).natDegree := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [show ofAdd (n+1) = ofAdd n*ofAdd 1 by rw [← ofAdd_add],mul_smul]
    apply (ih _).trans
    simpa only [QPolynomial.smul_def,pow_one] using shiftAut_natDegree_le q p

theorem CoeffQBound.mul {P Q : Op q} {D E : ℕ}
    (hP : CoeffQBound P D) (hQ : CoeffQBound Q E) : CoeffQBound (P*Q) (D+E) := by
  intro j
  rw [JonesRec.Ore.coeff_mul,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [map_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add (hP i)
    ((smul_natDegree_le q i (Q.coeff (j-i))).trans (hQ (j-i))))

theorem CoeffQBound.monomial_mul (P : Op q) (hP : CoeffQBound P D)
    (k : ℕ) : CoeffQBound (SkewPolynomial.monomial k 1*P) D := by
  intro j
  rw [JonesRec.Ore.coeff_monomial_mul]
  split_ifs
  · simpa using (smul_natDegree_le q k (P.coeff (j-k))).trans (hP (j-k))
  · simp

/-- Homogenization adds E-order and Q-degree budgets. It does not assume a
recurrence of f: the exact local relation L f=g and the already-proved lower
rank boundary recurrence P g=0 are its inputs. -/
theorem exists_bounded_homogenization
    (q : K) (hq : q ≠ 0) (L P : Op q) (hL : L ≠ 0) (hP : P ≠ 0)
    (d e D E : ℕ) (hLord : OrdLT L (d+1)) (hPord : OrdLT P (e+1))
    (hLD : CoeffQBound L D) (hPE : CoeffQBound P E)
    (f g : ℕ → K) (hrel : act q hq L f = g) (hboundary : act q hq P g = 0) :
    ∃ H : Op q, H ≠ 0 ∧ OrdLT H (d+e+1) ∧ CoeffQBound H (D+E) ∧ act q hq H f = 0 := by
  refine ⟨P*L,polynomial_mul_ne_zero hP hL,?_,?_,?_⟩
  · exact (hPord.mul hLord).mono (by omega)
  · simpa only [Nat.add_comm] using hPE.mul hLD
  · rw [act_mul,hrel,hboundary]


lemma ofCoefficients_ordLT (q : K) {d : ℕ} (c : Fin d → K[X]) :
    OrdLT (ofCoefficients q c) d := by
  intro j hj
  rw [ofCoefficients,coefficient_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [SkewPolynomial.coeff_monomial,if_neg]
  have hi := i.isLt
  omega

lemma ofCoefficients_CoeffQBound (q : K) {d : ℕ} (c : Fin d → K[X])
    (hc : ∀ i, (c i).natDegree ≤ D) : CoeffQBound (ofCoefficients q c) D := by
  intro j
  rw [ofCoefficients,coefficient_sum,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [SkewPolynomial.coeff_monomial]
  split_ifs
  · simpa using hc i
  · simp

/-- Explicit Q-degree version of the polynomial coefficient-space dependence
used for common left multiples. -/
lemma exists_bounded_polynomial_skew_relation {ι : Type*} [Fintype ι]
    (p : ι → Op q) (d : ℕ) (hp : ∀ i, OrdLT (p i) d)
    (hd : d < Fintype.card ι) (D : ℕ) (hD : ∀ i, CoeffQBound (p i) D) :
    ∃ c : ι → QPolynomial K q, (∃ i, c i ≠ 0) ∧
      (∀ i, ((QPolynomial.ofPoly q).symm (c i)).natDegree ≤ Fintype.card ι * D) ∧
      ∑ i, c i • p i = 0 := by
  classical
  let A : Matrix (Fin d) ι K[X] := fun j i => (QPolynomial.ofPoly q).symm ((p i).coeff j.val)
  obtain ⟨c,hc,hcD,hrel⟩ := exists_bounded_kernel_of_card
    (algebraMap K[X] (RatFunc K)) (RatFunc.algebraMap_injective K) A
    (by simpa using hd) D (fun j i => hD i j.val)
  refine ⟨fun i => QPolynomial.ofPoly q (c i),?_,?_,SkewPolynomial.ext_iff.mpr ?_⟩
  · obtain ⟨i,hi⟩ := hc
    exact ⟨i,(QPolynomial.ofPoly q).map_ne_zero_iff.mpr hi⟩
  · simpa using hcD
  · intro j
    simp only [coefficient_sum,coefficient_scalar,SkewPolynomial.coeff_zero]
    by_cases hj : j < d
    · have hh := congrArg (QPolynomial.ofPoly q) (hrel ⟨j,hj⟩)
      simpa only [map_sum,map_mul,A,RingEquiv.apply_symm_apply,map_zero,mul_comm] using hh
    · simp [hp _ j (by omega)]

/-- Common left multiples have an explicit E-order and Q-degree budget.
The coefficient dependence is derived from the finite operator matrices. -/
theorem exists_bounded_common_left_multiple
    (P Q : Op q) (hP : P ≠ 0) (hQ : Q ≠ 0) (m n D E : ℕ)
    (hPm : OrdLT P (m+1)) (hQn : OrdLT Q (n+1))
    (hPD : CoeffQBound P D) (hQE : CoeffQBound Q E) :
    ∃ U V : Op q, U ≠ 0 ∧ V ≠ 0 ∧ U*P = V*Q ∧
      OrdLT (U*P) (m+n+1) ∧
      CoeffQBound (U*P) ((m+n+2)*max D E+D) := by
  classical
  let fam : Fin (n+1) ⊕ Fin (m+1) → Op q :=
    Sum.elim (fun i => SkewPolynomial.monomial i.val 1*P)
      (fun i => SkewPolynomial.monomial i.val 1*Q)
  have hord : ∀ i, OrdLT (fam i) (m+n+1) := by
    intro i
    rcases i with i|i
    · exact ((ordLT_monomial (Nat.lt_succ_self i.val) (1:QPolynomial K q)).mul hPm).mono (by omega)
    · exact ((ordLT_monomial (Nat.lt_succ_self i.val) (1:QPolynomial K q)).mul hQn).mono (by omega)
  have hdegree : ∀ i, CoeffQBound (fam i) (max D E) := by
    intro i
    rcases i with i|i
    · exact fun j => ((hPD.monomial_mul P i.val) j).trans (le_max_left D E)
    · exact fun j => ((hQE.monomial_mul Q i.val) j).trans (le_max_right D E)
  obtain ⟨c,hc,hcD,hsum⟩ := exists_bounded_polynomial_skew_relation fam (m+n+1) hord
    (by simp; omega) (max D E) hdegree
  let U : Op q := ofCoefficients q (fun i : Fin (n+1) => (QPolynomial.ofPoly q).symm (c (.inl i)))
  let W : Op q := ofCoefficients q (fun i : Fin (m+1) => (QPolynomial.ofPoly q).symm (c (.inr i)))
  have he : U*P+W*Q=0 := by
    simpa only [Fintype.sum_sum_type,fam,Sum.elim_inl,Sum.elim_inr,
      scalar_monomial_mul,U,W,ofCoefficients,RingEquiv.apply_symm_apply,Finset.sum_mul] using hsum
  have hU : U ≠ 0 := by
    intro hu
    have hw : W=0 := by
      by_contra hw
      exact polynomial_mul_ne_zero hw hQ (by simpa [hu] using he)
    obtain ⟨i,hi⟩ := hc
    rcases i with i|i
    · have hh := congrArg (fun z : Op q => z.coeff i.val) hu
      have hh' : c (.inl i) = 0 := by
        simpa only [U,ofCoefficients,coefficient_sum_fin_monomial,RingEquiv.apply_symm_apply,SkewPolynomial.coeff_zero] using hh
      exact hi hh'
    · have hh := congrArg (fun z : Op q => z.coeff i.val) hw
      have hh' : c (.inr i) = 0 := by
        simpa only [W,ofCoefficients,coefficient_sum_fin_monomial,RingEquiv.apply_symm_apply,SkewPolynomial.coeff_zero] using hh
      exact hi hh'
  have hW : W ≠ 0 := by
    intro hw
    exact polynomial_mul_ne_zero hU hP (by simpa [hw] using he)
  have hUD : CoeffQBound U ((m+n+2)*max D E) := by
    apply ofCoefficients_CoeffQBound
    intro i
    simpa [Fintype.card_sum,Fintype.card_fin,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcD (.inl i)
  refine ⟨U,-W,hU,neg_ne_zero.mpr hW,?_,?_,hUD.mul hPD⟩
  · rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left he
  · exact ((ofCoefficients_ordLT q _).mul hPm).mono (by omega)

end
end JonesRec.Holonomic.PolynomialOreAction
#print axioms JonesRec.Holonomic.PolynomialOreAction.exists_bounded_homogenization
