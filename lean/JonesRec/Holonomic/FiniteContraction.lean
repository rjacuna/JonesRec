import JonesRec.Holonomic.FiniteSummation

/-! Finite-support contraction with a fixed number of independent integer
coordinates. The support may vary with external parameters; the index type
and hence the summation dimension do not. -/
namespace JonesRec.Holonomic.FiniteContraction
noncomputable section
variable {K : Type*} [Field K]

theorem product_finiteSupport {ι α : Type*} [Fintype ι]
    (f : ι → α → K) (hf : ∀ i, Function.HasFiniteSupport (f i)) :
    Function.HasFiniteSupport (fun x : ι → α => ∏ i, f i (x i)) := by
  classical
  apply (Fintype.piFinset (fun i => (hf i).toFinset)).finite_toSet.subset
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  apply (hf i).mem_toFinset.mpr
  intro hz
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hz)

/-- A fixed product of finite sums is one finite-support integer tuple sum.
This is distribution with proved support, not a holonomicity assumption. -/
theorem product_finsum {ι α : Type*} [Fintype ι]
    (f : ι → α → K) (hf : ∀ i, Function.HasFiniteSupport (f i)) :
    (∏ i, ∑ᶠ z : α, f i z) = ∑ᶠ x : ι → α, ∏ i, f i (x i) := by
  classical
  have hs : Function.support (fun x : ι → α => ∏ i, f i (x i)) ⊆
      (Fintype.piFinset (fun i => (hf i).toFinset) : Set (ι → α)) := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    apply (hf i).mem_toFinset.mpr
    intro hz
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  rw [finsum_eq_sum_of_support_subset _ hs]
  simp_rw [finsum_eq_sum _ (hf _)]
  exact Finset.prod_univ_sum _ _

/-- Product support in two independent coordinates, used for the two Racah
sums in an actual generator block. -/
theorem separated_product_finiteSupport {α β : Type*} (f : α → K) (g : β → K)
    (hf : Function.HasFiniteSupport f) (hg : Function.HasFiniteSupport g) :
    Function.HasFiniteSupport (fun p : α × β => f p.1 * g p.2) := by
  apply (hf.prod hg).subset
  intro p hp
  exact mul_ne_zero_iff.mp hp

theorem mul_finsums {α β : Type*} (f : α → K) (g : β → K)
    (hf : Function.HasFiniteSupport f) (hg : Function.HasFiniteSupport g) :
    (∑ᶠ a, f a) * (∑ᶠ b, g b) = ∑ᶠ p : α × β, f p.1 * g p.2 := by
  rw [finsum_curry _ (separated_product_finiteSupport f g hf hg)]
  simp only [← mul_finsum, ← finsum_mul]

end
end JonesRec.Holonomic.FiniteContraction
