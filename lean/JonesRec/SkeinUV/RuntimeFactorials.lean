import JonesRec.SkeinUV.QuantumFactorial

/-! Finite products actually evaluated by generic.py:Rat.value, before
grouping different affine coefficient pairs. The label base records the
group's least constant coefficient; the remaining factors are its tail. -/
namespace JonesRec.SkeinUV
variable {K : Type*} [Field K]

noncomputable def genericConstantFactorial (A u v : Kˣ) (n : ℕ) : K :=
  ∏ k ∈ Finset.range n, genericQi A u v (Label.constant (k+1))

noncomputable def genericTail (A u v : Kˣ) (base : Label) (len : ℕ) : K :=
  ∏ k ∈ Finset.range len, genericQi A u v (base.add (Label.constant (k+1)))

theorem genericConstantFactorial_specialize (A : Kˣ) (a b : ℤ) (n : ℕ)
    (hden : (A : K)^2 - (A : K)^(-2 : ℤ) ≠ 0) :
    genericConstantFactorial A (A^a) (A^b) n = quantumFactorial A n := by
  apply Finset.prod_congr rfl
  intro k _
  apply genericQi_specialize A _ a b (k+1) _ hden
  simp

theorem genericTail_specialize (A : Kˣ) (a b : ℤ) (base : Label) (n len : ℕ)
    (hbase : base.evaluate a b = (n : ℤ))
    (hden : (A : K)^2 - (A : K)^(-2 : ℤ) ≠ 0) :
    genericTail A (A^a) (A^b) base len = quantumTail A n len := by
  apply Finset.prod_congr rfl
  intro k _
  apply genericQi_specialize A _ a b (n+k+1) _ hden
  simp [hbase, add_assoc]

/-- A generic factorial group's finite tails have exactly the original
factorial-ratio value after regular integer-color specialization. -/
theorem genericFactorialGroup_specialize {ι : Type*} (s : Finset ι)
    (A : Kˣ) (a b : ℤ) (base : Label) (lo N : ℕ)
    (orders : ι → ℕ) (e : ι → ℤ)
    (hbase : base.evaluate a b = (lo : ℤ))
    (hlo : lo ≤ N) (horders : ∀ i, lo ≤ orders i ∧ orders i ≤ N)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ N → balanced A k ≠ 0)
    (hden : (A : K)^2 - (A : K)^(-2 : ℤ) ≠ 0)
    (hbalanced : ∑ i ∈ s, e i = 0) :
    (∏ i ∈ s, genericTail A (A^a) (A^b) base (orders i-lo) ^ e i) =
      ∏ i ∈ s, quantumFactorial A (orders i) ^ e i := by
  calc
    (∏ i ∈ s, genericTail A (A^a) (A^b) base (orders i-lo) ^ e i) =
        ∏ i ∈ s, quantumTail A lo (orders i-lo) ^ e i := by
      apply Finset.prod_congr rfl
      intro i _
      rw [genericTail_specialize A a b base lo (orders i-lo) hbase hden]
    _ = _ := (quantumFactorial_balanced_group s A lo N orders e hlo horders hf hbalanced).symm

end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.genericConstantFactorial_specialize
#print axioms JonesRec.SkeinUV.genericTail_specialize
#print axioms JonesRec.SkeinUV.genericFactorialGroup_specialize
