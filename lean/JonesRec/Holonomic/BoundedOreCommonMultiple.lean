import JonesRec.Holonomic.MixedCoefficientHeight
import JonesRec.Holonomic.OreCommonMultiple

namespace JonesRec.Ore
open Polynomial SkewPolynomial Multiplicative
noncomputable section
variable {R K F : Type*} [CommRing R] [Field K] [Field F]
  [MulSemiringAction (Multiplicative ℕ) F]

/-- Bounded polynomial coefficients of a skew relation, extracted from finite
polynomial lifts of its coefficient matrix. The lift is algebraic data, not
an assumed scalar recurrence or a kernel vector. -/
theorem exists_bidegree_skew_relation_of_scaled_lifts {ι : Type*} [Fintype ι]
    (f : Polynomial R →+* K) (hf : Function.Injective f)
    (φ : Polynomial (Polynomial R) →+* F) (_hφ : Function.Injective φ)
    (fam : ι → SkewPolynomial F) (d : ℕ) (hd : d < Fintype.card ι)
    (hord : ∀ i, OrdLT (fam i) d)
    (p : Matrix (Fin d) ι (Polynomial (Polynomial R)))
    (δ : Fin d → F) (hδ : ∀ j, δ j ≠ 0)
    (hmap : ∀ j i, φ (p j i) = δ j * (fam i).coeff j.val)
    (D w : ℕ) (hp : ∀ j i, (p j i).natDegree ≤ D)
    (hw : ∀ j i k, ((p j i).coeff k).natDegree ≤ w) :
    ∃ c : ι → Polynomial (Polynomial R), (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ Fintype.card ι*D) ∧
      (∀ i k, ((c i).coeff k).natDegree ≤
        (Fintype.card ι*(Fintype.card ι*D+1))*w) ∧
      ∑ i, φ (c i) • fam i = 0 := by
  classical
  obtain ⟨c,hc,hcq,hca,hcr⟩ := exists_bidegree_bounded_kernel f hf p
    (by simpa using hd) D w hp hw
  refine ⟨c,hc,hcq,hca,?_⟩
  apply SkewPolynomial.ext_iff.mpr
  intro j
  rw [coeff_finset_sum]
  simp only [coeff_scalar,SkewPolynomial.coeff_zero]
  by_cases hj : j < d
  · have hh := congrArg φ (hcr ⟨j,hj⟩)
    have hz : δ ⟨j,hj⟩ * (∑ i, φ (c i)*(fam i).coeff j) = 0 := by
      simpa only [map_sum,map_mul,map_zero,hmap,Finset.mul_sum,
        mul_assoc,mul_comm,mul_left_comm] using hh
    exact (mul_eq_zero.mp hz).resolve_left (hδ ⟨j,hj⟩)
  · simp only [hord _ j (by omega),mul_zero,Finset.sum_const_zero]

/-- Nonzero common left multipliers with simultaneous coefficient degree
budgets. Polynomial lifts of the finitely many shifted input coefficients
are the only extra data: no common multiple or annihilator is an input. -/
theorem exists_bidegree_common_left_multiple_of_scaled_lifts
    (f : Polynomial R →+* K) (hf : Function.Injective f)
    (φ : Polynomial (Polynomial R) →+* F) (hφ : Function.Injective φ)
    (P Q : SkewPolynomial F) (m n : ℕ) (hP : ExactOrd P m) (hQ : ExactOrd Q n)
    (p : Matrix (Fin (m+n+1)) (Fin (n+1) ⊕ Fin (m+1)) (Polynomial (Polynomial R)))
    (δ : Fin (m+n+1) → F) (hδ : ∀ j, δ j ≠ 0)
    (hmap : ∀ j i, φ (p j i) = δ j *
      ((Sum.elim (fun k : Fin (n+1) => SkewPolynomial.monomial k.val 1*P)
        (fun k : Fin (m+1) => SkewPolynomial.monomial k.val 1*Q)) i).coeff j.val)
    (D w : ℕ) (hp : ∀ j i, (p j i).natDegree ≤ D)
    (hw : ∀ j i k, ((p j i).coeff k).natDegree ≤ w) :
    ∃ u : Fin (n+1) → Polynomial (Polynomial R),
    ∃ v : Fin (m+1) → Polynomial (Polynomial R),
      (∀ i, (u i).natDegree ≤ (m+n+2)*D) ∧
      (∀ i, (v i).natDegree ≤ (m+n+2)*D) ∧
      (∀ i k, ((u i).coeff k).natDegree ≤ ((m+n+2)*((m+n+2)*D+1))*w) ∧
      (∀ i k, ((v i).coeff k).natDegree ≤ ((m+n+2)*((m+n+2)*D+1))*w) ∧
      let U := ∑ i, SkewPolynomial.monomial i.val (φ (u i))
      let V := ∑ i, SkewPolynomial.monomial i.val (φ (v i))
      U ≠ 0 ∧ V ≠ 0 ∧ U*P=V*Q := by
  classical
  let fam : Fin (n+1) ⊕ Fin (m+1) → SkewPolynomial F :=
    Sum.elim (fun i => SkewPolynomial.monomial i.val 1*P)
      (fun i => SkewPolynomial.monomial i.val 1*Q)
  have hord : ∀ i, OrdLT (fam i) (m+n+1) := by
    intro i
    rcases i with i | i
    · exact ((ordLT_monomial (Nat.lt_succ_self i.val) (1:F)).mul hP.1).mono (by omega)
    · exact ((ordLT_monomial (Nat.lt_succ_self i.val) (1:F)).mul hQ.1).mono (by omega)
  obtain ⟨c,hc,hcq,hca,hcr⟩ := exists_bidegree_skew_relation_of_scaled_lifts f hf φ hφ fam (m+n+1)
    (by simp; omega) hord p δ hδ hmap D w hp hw
  let U := ∑ i : Fin (n+1), SkewPolynomial.monomial i.val (φ (c (.inl i)))
  let W := ∑ i : Fin (m+1), SkewPolynomial.monomial i.val (φ (c (.inr i)))
  have he : U*P+W*Q=0 := by
    simpa only [Fintype.sum_sum_type,fam,Sum.elim_inl,Sum.elim_inr,
      scalar_mul_monomial,U,W,Finset.sum_mul] using hcr
  have hPn : P ≠ 0 := by intro hh; exact hP.2 (by simp [hh])
  have hQn : Q ≠ 0 := by intro hh; exact hQ.2 (by simp [hh])
  have hU : U ≠ 0 := by
    intro hu
    have hw : W=0 := (mul_eq_zero.mp (by simpa [hu] using he)).resolve_right hQn
    obtain ⟨i,hi⟩ := hc
    rcases i with i | i
    · apply hi
      apply hφ
      have hh := congrArg (fun z : SkewPolynomial F => z.coeff i.val) hu
      simpa only [U,coeff_sum_fin_monomial,SkewPolynomial.coeff_zero,map_zero] using hh
    · apply hi
      apply hφ
      have hh := congrArg (fun z : SkewPolynomial F => z.coeff i.val) hw
      simpa only [W,coeff_sum_fin_monomial,SkewPolynomial.coeff_zero,map_zero] using hh
  have hW : W ≠ 0 := by
    intro hw
    exact mul_ne_zero hU hPn (by simpa [hw] using he)
  refine ⟨(fun i => c (.inl i)),(fun i => -c (.inr i)),?_,?_,?_,?_,?_⟩
  · intro i
    simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcq (.inl i)
  · intro i
    simpa only [Polynomial.natDegree_neg,Fintype.card_sum,Fintype.card_fin,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcq (.inr i)
  · intro i k
    simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hca (.inl i) k
  · intro i k
    simpa only [Polynomial.coeff_neg,Polynomial.natDegree_neg,Fintype.card_sum,Fintype.card_fin,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hca (.inr i) k
  · change U ≠ 0 ∧ (∑ i : Fin (m+1), SkewPolynomial.monomial i.val (φ (-c (.inr i)))) ≠ 0 ∧ _
    have hv : (∑ i : Fin (m+1), SkewPolynomial.monomial i.val (φ (-c (.inr i)))) = -W := by
      simp only [map_neg,Finset.sum_neg_distrib,W]
    rw [hv]
    refine ⟨hU,neg_ne_zero.mpr hW,?_⟩
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left he
end
end JonesRec.Ore
#print axioms JonesRec.Ore.exists_bidegree_common_left_multiple_of_scaled_lifts
