import JonesRec.Ore.BoundedKernelRank
import JonesRec.Holonomic.ClearedRelations

/-! Quantitative dimension counting for cleared numerator families.
There is no rank witness or chosen output column among the inputs. -/
namespace JonesRec.Ore
open Polynomial Matrix
noncomputable section

theorem exists_bounded_kernel_of_card
    {R K α β : Type*} [CommRing R] [Field K] [Fintype α] [Fintype β]
    (f : R[X] →+* K) (hf : Function.Injective f) (A : Matrix α β R[X])
    (hcard : Fintype.card α < Fintype.card β)
    (w : ℕ) (hA : ∀ i j, (A i j).natDegree ≤ w) :
    ∃ c : β → R[X], (∃ j, c j ≠ 0) ∧
      (∀ j, (c j).natDegree ≤ Fintype.card β * w) ∧
      ∀ i, ∑ j, A i j * c j = 0 := by
  classical
  let v : β → α → K := fun j i => f (A i j)
  have hn : ¬ LinearIndependent K v := by
    intro h
    have hh := h.fintype_card_le_finrank
    simp only [Module.finrank_pi] at hh
    omega
  rw [linearIndependent_iff_notMem_span] at hn
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  let γ := {k : β // k ≠ j}
  have hsp : v j ∈ Submodule.span K (Set.range (fun k : γ => v k.val)) := by
    have he : v '' (Set.univ \ {j}) = Set.range (fun k : γ => v k.val) := by
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, by simpa using hk⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k.val, by simpa using k.property, rfl⟩
    rwa [he] at hj
  obtain ⟨p, c, hp, hpd, hcd, hrel⟩ := exists_bounded_relation_of_mem_span
    f hf (fun i (k : γ) => A i k.val) (fun i => A i j) hsp w
    (fun i k => hA i k.val) (fun i => hA i j)
  have hcγ : Fintype.card γ ≤ Fintype.card β :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hbudget := Nat.mul_le_mul_right w hcγ
  let c' : β → R[X] := fun k => (if k = j then p else 0) +
    ∑ l : γ, if l.val = k then c l else 0
  refine ⟨c', ⟨j, ?_⟩, ?_, ?_⟩
  · have hz : (∑ l : γ, if l.val = j then c l else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      exact if_neg l.property
    simpa [c', hz] using hp
  · intro k
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · split_ifs
      · exact hpd.trans hbudget
      · simp
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro l _
      split_ifs
      · exact (hcd l).trans hbudget
      · simp
  · intro i
    have heq : (∑ k, A i k * c' k) = p * A i j + ∑ l : γ, A i l.val * c l := by
      simp only [c', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [mul_ite, mul_comm]
    rw [heq]
    exact hrel i

/-- Quantitative Sister-Celine coefficient counting. Cleared numerators
have coefficients in R[q]; a finite internal-monomial enclosure with fewer
elements than shifted terms gives a nonzero polynomial relation. Its q-degree
budget depends only on the input coefficient budget and the term count. -/
theorem exists_bounded_relation_of_support_card
    {R K σ ι : Type*} [CommRing R] [Field K] [Fintype ι]
    (f : R[X] →+* K) (hf : Function.Injective f)
    (p : ι → MvPolynomial σ R[X]) (S : Finset (σ →₀ ℕ))
    (hs : ∀ i, (p i).support ⊆ S) (hcard : S.card < Fintype.card ι)
    (w : ℕ) (hw : ∀ i e, e ∈ S → (MvPolynomial.coeff e (p i)).natDegree ≤ w) :
    ∃ c : ι → R[X], (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ Fintype.card ι * w) ∧ ∑ i, c i • p i = 0 := by
  classical
  let A : Matrix S ι R[X] := fun e i => MvPolynomial.coeff e.val (p i)
  obtain ⟨c, hc, hd, hr⟩ := exists_bounded_kernel_of_card f hf A
    (by simpa using hcard) w (fun e i => hw i e.val e.property)
  refine ⟨c, hc, hd, ?_⟩
  apply MvPolynomial.ext
  intro e
  by_cases he : e ∈ S
  · have h := hr ⟨e, he⟩
    simpa [A, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, mul_comm] using h
  · have hz : ∀ i, MvPolynomial.coeff e (p i) = 0 := by
      intro i
      apply MvPolynomial.notMem_support_iff.mp
      exact fun h => he (hs i h)
    simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, hz]

/-- Rectangular monomial-box version with an explicit coefficient budget. -/
theorem exists_bounded_relation_of_box_count
    {R K ι : Type*} [CommRing R] [Field K] [Fintype ι] {r : ℕ}
    (f : R[X] →+* K) (hf : Function.Injective f)
    (p : ι → MvPolynomial (Fin r) R[X]) (D w : ℕ)
    (hs : ∀ i e, e ∈ (p i).support → ∀ j, e j ≤ D)
    (hcard : (D + 1) ^ r < Fintype.card ι)
    (hw : ∀ i e, (MvPolynomial.coeff e (p i)).natDegree ≤ w) :
    ∃ c : ι → R[X], (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ Fintype.card ι * w) ∧ ∑ i, c i • p i = 0 := by
  apply exists_bounded_relation_of_support_card f hf p (Holonomic.monomialBox r D)
  · intro i e he
    exact Holonomic.mem_monomialBox e (hs i e he)
  · exact lt_of_le_of_lt (Holonomic.monomialBox_card_le r D) hcard
  · exact fun i e _ => hw i e

/-- An explicitly sized bounded relation, with the dimension inequality
discharged by `rectangular_count`. Only the compiler's support and coefficient
degree estimates remain as hypotheses. -/
theorem exists_bounded_rectangular_relation
    {R K : Type*} [CommRing R] [Field K]
    (f : R[X] →+* K) (hf : Function.Injective f) (r a b c w : ℕ)
    (p : (Fin (Holonomic.externalCount r b) ×
      (Fin r → Fin (Holonomic.internalCount r a b c))) → MvPolynomial (Fin r) R[X])
    (hs : ∀ i e, e ∈ (p i).support → ∀ j,
      e j ≤ a * Holonomic.externalCount r b + b * Holonomic.internalCount r a b c + c)
    (hw : ∀ i e, (MvPolynomial.coeff e (p i)).natDegree ≤ w) :
    ∃ z : (Fin (Holonomic.externalCount r b) ×
      (Fin r → Fin (Holonomic.internalCount r a b c))) → R[X],
      (∃ i, z i ≠ 0) ∧
      (∀ i, (z i).natDegree ≤
        (Holonomic.externalCount r b * Holonomic.internalCount r a b c ^ r) * w) ∧
      ∑ i, z i • p i = 0 := by
  have hc : Fintype.card (Fin (Holonomic.externalCount r b) ×
      (Fin r → Fin (Holonomic.internalCount r a b c))) =
      Holonomic.externalCount r b * Holonomic.internalCount r a b c ^ r := by simp
  have hd := Holonomic.rectangular_count r a b c
  change (a * Holonomic.externalCount r b + b * Holonomic.internalCount r a b c + c + 1)^r <
    Holonomic.externalCount r b * Holonomic.internalCount r a b c ^ r at hd
  simpa only [hc] using exists_bounded_relation_of_box_count f hf p _ w hs
    (by rw [hc]; exact hd) hw

end
end JonesRec.Ore
