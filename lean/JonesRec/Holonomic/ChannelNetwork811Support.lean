import JonesRec.Holonomic.ChannelNetwork811

/-! Actual support of the three-edge source, including color-dependent boxes.
These identities permit a common finite summation box for shifted colors. -/
namespace JonesRec.Holonomic.ChannelNetwork811
open QSeries
variable {K : Type*} [Field K]

noncomputable def term (v : K) (n k1 k2 k3 : ℕ) : K :=
  NewtonSource811.edgeWeight v n k1 * NewtonSource811.edgeWeight v n k2 *
  NewtonSource811.edgeWeight v n k3 *
  TwistedChannel.source true v n k1 * TwoIndexChannel.source false v n k1 k2 *
  TwoIndexChannel.source true v n k2 k3 * TwistedChannel.source false v n k3

theorem term_support (v : K) (n k1 k2 k3 : ℕ)
    (h : n < k1 ∨ n < k2 ∨ n < k3) : term v n k1 k2 k3 = 0 := by
  unfold term
  rcases h with h | h | h
  · rw [TwistedChannel.source_support true v n k1 h]
    simp only [mul_zero,zero_mul]
  · rw [TwoIndexChannel.source_support_right false v n k1 k2 h]
    simp only [mul_zero,zero_mul]
  · rw [TwistedChannel.source_support false v n k3 h,mul_zero]

private def box (b : ℕ) : Finset (ℕ × (ℕ × ℕ)) :=
  Finset.range b ×ˢ (Finset.range b ×ˢ Finset.range b)

private theorem mem_box {b : ℕ} {p : ℕ × (ℕ × ℕ)} :
    p ∈ box b ↔ p.1 < b ∧ p.2.1 < b ∧ p.2.2 < b := by
  simp only [box,Finset.mem_product,Finset.mem_range]

theorem term_finiteSupport (v : K) (n : ℕ) :
    Function.HasFiniteSupport (fun p : ℕ × (ℕ × ℕ) => term v n p.1 p.2.1 p.2.2) := by
  apply (box (n+1)).finite_toSet.subset
  intro p hp
  apply mem_box.mpr
  have h1 : p.1 ≤ n := by
    by_contra h
    exact hp (term_support v n _ _ _ (Or.inl (by omega)))
  have h2 : p.2.1 ≤ n := by
    by_contra h
    exact hp (term_support v n _ _ _ (Or.inr (Or.inl (by omega))))
  have h3 : p.2.2 ≤ n := by
    by_contra h
    exact hp (term_support v n _ _ _ (Or.inr (Or.inr (by omega))))
  exact ⟨by omega,by omega,by omega⟩

/-- An enlarged common box adds only proved zero source terms. -/
theorem box_sum_eq (v : K) (n b : ℕ) (h : n+1 ≤ b) :
    (∑ k1 ∈ Finset.range b, ∑ k2 ∈ Finset.range b,
      ∑ k3 ∈ Finset.range b, term v n k1 k2 k3) =
    ∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
      ∑ k3 ∈ Finset.range (n+1), term v n k1 k2 k3 := by
  have hs : box (n+1) ⊆ box b := by
    intro p hp
    have hp := mem_box.mp hp
    exact mem_box.mpr ⟨lt_of_lt_of_le hp.1 h,lt_of_lt_of_le hp.2.1 h,
      lt_of_lt_of_le hp.2.2 h⟩
  have he := Finset.sum_subset hs (f := fun p => term v n p.1 p.2.1 p.2.2)
    (by
      intro p hp hsmall
      have hh : n < p.1 ∨ n < p.2.1 ∨ n < p.2.2 := by
        by_contra hz
        simp only [not_or,not_lt] at hz
        exact hsmall (mem_box.mpr ⟨by omega,by omega,by omega⟩)
      exact term_support v n _ _ _ hh)
  simpa only [box,Finset.sum_product] using he.symm

theorem channelSource_eq_box (v : K) (n b : ℕ) (h : n+1 ≤ b) :
    channelSource v n = TwistedSource811.scale v n *
      ∑ k1 ∈ Finset.range b, ∑ k2 ∈ Finset.range b,
        ∑ k3 ∈ Finset.range b, term v n k1 k2 k3 := by
  rw [box_sum_eq v n b h]
  rfl

#print axioms term_support
#print axioms term_finiteSupport
#print axioms channelSource_eq_box
end JonesRec.Holonomic.ChannelNetwork811
