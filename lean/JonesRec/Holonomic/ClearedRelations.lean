import Mathlib

/-! The finite coefficient-space argument underlying k-free relation search.
The inputs are cleared shift numerators and a support enclosure, not an
annihilator or a presumed successful search. -/
namespace JonesRec.Holonomic

variable {K σ ι : Type*} [Field K] [Fintype ι]

/-- More cleared shifted terms than possible monomials force a nonzero
coefficient relation. This is the exact linear-algebra step in the
Sister-Celine/Wilf-Zeilberger dimension argument. -/
theorem exists_relation_of_support_card (p : ι → MvPolynomial σ K)
    (S : Finset (σ →₀ ℕ))
    (hs : ∀ i, (p i).support ⊆ S) (hcard : S.card < Fintype.card ι) :
    ∃ c : ι → K, (∃ i, c i ≠ 0) ∧ ∑ i, c i • p i = 0 := by
  classical
  let v : ι → S → K := fun i e => MvPolynomial.coeff e.val (p i)
  have hn : ¬ LinearIndependent K v := by
    intro h
    have hh := h.fintype_card_le_finrank
    simp only [Module.finrank_pi, Fintype.card_coe] at hh
    omega
  obtain ⟨c, hc, hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨c, hi, ?_⟩
  ext e
  by_cases he : e ∈ S
  · have h := congrFun hc ⟨e, he⟩
    simpa [v, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul] using h
  · have hz : ∀ i, MvPolynomial.coeff e (p i) = 0 := by
      intro i
      apply MvPolynomial.notMem_support_iff.mp
      exact fun h => he (hs i h)
    simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, hz]

/-- Monomial support box, with no assumption that every monomial is present. -/
noncomputable def monomialBox (r D : ℕ) : Finset (Fin r →₀ ℕ) :=
  Finset.univ.image (fun e : Fin r → Fin (D + 1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (e i).val))

theorem monomialBox_card_le (r D : ℕ) :
    (monomialBox r D).card ≤ (D + 1) ^ r := by
  classical
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin r → Fin (D+1))))
    (f := fun e : Fin r → Fin (D+1) =>
      Finsupp.equivFunOnFinite.symm (fun i => (e i).val))
  simpa [monomialBox, Fintype.card_fun] using h

theorem mem_monomialBox {r D : ℕ} (e : Fin r →₀ ℕ)
    (he : ∀ j, e j ≤ D) : e ∈ monomialBox r D := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨fun j => ⟨e j, by have := he j; omega⟩, Finset.mem_univ _, ?_⟩
  apply Finsupp.ext
  intro j
  simp

/-- Concrete degree-box version: it needs only support bounds and the count,
not an explicit kernel vector or a successful ansatz search. -/
theorem exists_relation_of_box_count {r : ℕ} (p : ι → MvPolynomial (Fin r) K)
    (D : ℕ) (hs : ∀ i e, e ∈ (p i).support → ∀ j, e j ≤ D)
    (hcard : (D + 1) ^ r < Fintype.card ι) :
    ∃ c : ι → K, (∃ i, c i ≠ 0) ∧ ∑ i, c i • p i = 0 := by
  apply exists_relation_of_support_card p (monomialBox r D)
  · intro i e he
    exact mem_monomialBox e (hs i e he)
  · exact lt_of_le_of_lt (monomialBox_card_le r D) hcard

/-- A safe rectangular choice for the dimension argument. If cleared
numerators indexed by J external shifts and K^r internal shifts have degree
at most a*J+b*K+c in each internal variable, these choices guarantee that
there are strictly more unknowns than coefficient equations. -/
theorem rectangular_count (r a b c : ℕ) :
    let J := (b + 1) ^ r + 1
    let L := a * J + c + 1
    (a * J + b * L + c + 1) ^ r < J * L ^ r := by
  dsimp
  let J := (b + 1) ^ r + 1
  let L := a * J + c + 1
  change (a * J + b * L + c + 1) ^ r < J * L ^ r
  have he : a * J + b * L + c + 1 = (b + 1) * L := by
    dsimp [L]; ring
  rw [he, mul_pow]
  apply Nat.mul_lt_mul_of_pos_right
  · dsimp [J]; omega
  · exact pow_pos (by dsimp [L]; omega) r

def externalCount (r b : ℕ) : ℕ := (b + 1) ^ r + 1
def internalCount (r a b c : ℕ) : ℕ := a * externalCount r b + c + 1

/-- A terminating, explicitly sized coefficient space. The proper-term
compiler's task is to establish the displayed linear support-growth bound
for its cleared numerators; a nontrivial relation then follows without search. -/
theorem exists_rectangular_relation (r a b c : ℕ)
    (p : (Fin (externalCount r b) × (Fin r → Fin (internalCount r a b c))) →
      MvPolynomial (Fin r) K)
    (hs : ∀ i e, e ∈ (p i).support → ∀ j,
      e j ≤ a * externalCount r b + b * internalCount r a b c + c) :
    ∃ w : (Fin (externalCount r b) × (Fin r → Fin (internalCount r a b c))) → K,
      (∃ i, w i ≠ 0) ∧ ∑ i, w i • p i = 0 := by
  classical
  apply exists_relation_of_box_count p _ hs
  have hc : Fintype.card (Fin (externalCount r b) × (Fin r → Fin (internalCount r a b c))) =
      externalCount r b * internalCount r a b c ^ r := by simp
  rw [hc]
  exact rectangular_count r a b c

end JonesRec.Holonomic
