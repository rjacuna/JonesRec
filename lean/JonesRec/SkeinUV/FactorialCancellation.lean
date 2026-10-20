import JonesRec.SkeinUV.Labels

/-! Algebra behind Rat.value's cancellation of a common factorial prefix.
All factors are units. Connecting the factors to quantum factorials requires
their nonvanishing and finite-tail factorization; those are not assumed away
by interpreting division by zero as a valid cancellation. -/
namespace JonesRec.SkeinUV
variable {ι G : Type*} [CommGroup G]

theorem prod_fixed_zpow (s : Finset ι) (base : G) (e : ι → ℤ) :
    (∏ i ∈ s, base ^ e i) = base ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, zpow_add]

/-- A balanced factorial group has no dependence on its common prefix. -/
theorem cancel_common_prefix (s : Finset ι) (base : G)
    (tail : ι → G) (e : ι → ℤ) (hbalanced : ∑ i ∈ s, e i = 0) :
    (∏ i ∈ s, (base * tail i) ^ e i) = ∏ i ∈ s, tail i ^ e i := by
  simp_rw [mul_zpow]
  rw [Finset.prod_mul_distrib, prod_fixed_zpow, hbalanced, zpow_zero, one_mul]

theorem factorial_group_to_tails (s : Finset ι) (factorial tail : ι → G)
    (base : G) (e : ι → ℤ)
    (hfactor : ∀ i ∈ s, factorial i = base * tail i)
    (hbalanced : ∑ i ∈ s, e i = 0) :
    (∏ i ∈ s, factorial i ^ e i) = ∏ i ∈ s, tail i ^ e i := by
  calc
    (∏ i ∈ s, factorial i ^ e i) = ∏ i ∈ s, (base * tail i) ^ e i := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hfactor i hi]
    _ = _ := cancel_common_prefix s base tail e hbalanced

end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.cancel_common_prefix
#print axioms JonesRec.SkeinUV.factorial_group_to_tails
