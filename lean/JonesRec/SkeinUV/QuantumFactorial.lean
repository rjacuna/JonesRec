import JonesRec.SkeinUV.Coefficients
import JonesRec.SkeinUV.FactorialCancellation
import Lean.Elab.Tactic.Omega

/-! Finite quantum-factorial products matched to generic.py:Rat.value.
Quantum factors are the balanced Laurent values already linked to genericQi.
No root-of-unity or zero-factor cancellation is silently allowed. -/
namespace JonesRec.SkeinUV
variable {K : Type*} [Field K]

noncomputable def quantumFactorial (A : Kˣ) (n : ℕ) : K :=
  ∏ k ∈ Finset.range n, balanced A (k+1)

noncomputable def quantumTail (A : Kˣ) (base len : ℕ) : K :=
  ∏ k ∈ Finset.range len, balanced A (base+k+1)

@[simp] theorem quantumFactorial_zero (A : Kˣ) : quantumFactorial A 0 = 1 := by
  simp [quantumFactorial]

theorem quantumFactorial_succ (A : Kˣ) (n : ℕ) :
    quantumFactorial A (n+1) = quantumFactorial A n * balanced A (n+1) := by
  exact Finset.prod_range_succ _ _

theorem quantumFactorial_add (A : Kˣ) (base len : ℕ) :
    quantumFactorial A (base+len) = quantumFactorial A base * quantumTail A base len := by
  exact Finset.prod_range_add _ _ _

theorem quantumFactorial_split (A : Kˣ) (lo hi : ℕ) (h : lo ≤ hi) :
    quantumFactorial A hi = quantumFactorial A lo * quantumTail A lo (hi-lo) := by
  simpa only [Nat.add_sub_of_le h] using quantumFactorial_add A lo (hi-lo)

theorem quantumFactorial_ne_zero (A : Kˣ) (N n : ℕ) (hn : n ≤ N)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ N → balanced A k ≠ 0) :
    quantumFactorial A n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have hk' := Finset.mem_range.mp hk
  exact hf (k+1) (by omega) (by omega)

theorem quantumTail_ne_zero (A : Kˣ) (lo hi : ℕ) (h : lo ≤ hi)
    (hf : quantumFactorial A hi ≠ 0) : quantumTail A lo (hi-lo) ≠ 0 := by
  intro hz
  apply hf
  rw [quantumFactorial_split A lo hi h, hz, mul_zero]

/-- The finite tail is the exact factorial ratio on the regular domain. -/
theorem quantumFactorial_div (A : Kˣ) (lo hi : ℕ) (h : lo ≤ hi)
    (hlo : quantumFactorial A lo ≠ 0) :
    quantumFactorial A hi / quantumFactorial A lo = quantumTail A lo (hi-lo) := by
  apply (div_eq_iff hlo).mpr
  rw [mul_comm, ← quantumFactorial_split A lo hi h]

theorem balanced_ne_zero_of_numerator (A : Kˣ) (n : ℕ)
    (h : (A : K)^(2*(n : ℤ)) ≠ (A : K)^(-(2*(n : ℤ)))) : balanced A n ≠ 0 := by
  intro hz
  have he := balanced_mul A n
  rw [hz, mul_zero] at he
  exact h (sub_eq_zero.mp he.symm)

theorem balanced_ne_zero_of_power (A : Kˣ) (n : ℕ)
    (h : (A : K)^(4*(n : ℤ)) ≠ 1) : balanced A n ≠ 0 := by
  apply balanced_ne_zero_of_numerator
  intro he
  have hnz : (A : K)^(2*(n : ℤ)) ≠ 0 := zpow_ne_zero _ (Units.ne_zero A)
  have hm := congrArg (fun x : K => x * (A : K)^(2*(n : ℤ))) he
  rw [zpow_neg, inv_mul_cancel₀ hnz] at hm
  apply h
  rw [show 4*(n : ℤ) = 2*(n : ℤ)+2*(n : ℤ) by ring,
    zpow_add₀ (Units.ne_zero A)]
  exact hm

theorem quantumFactorial_ne_zero_of_powers (A : Kˣ) (N n : ℕ) (hn : n ≤ N)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ N → (A : K)^(4*(k : ℤ)) ≠ 1) :
    quantumFactorial A n ≠ 0 := by
  apply quantumFactorial_ne_zero A N n hn
  intro k hk hN
  exact balanced_ne_zero_of_power A k (h k hk hN)

theorem quantumFactorial_balanced_group {ι : Type*} (s : Finset ι)
    (A : Kˣ) (lo N : ℕ) (orders : ι → ℕ) (e : ι → ℤ)
    (hlo : lo ≤ N) (horders : ∀ i, lo ≤ orders i ∧ orders i ≤ N)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ N → balanced A k ≠ 0)
    (hbalanced : ∑ i ∈ s, e i = 0) :
    (∏ i ∈ s, quantumFactorial A (orders i) ^ e i) =
      ∏ i ∈ s, quantumTail A lo (orders i-lo) ^ e i := by
  classical
  let base : Kˣ := Units.mk0 (quantumFactorial A lo)
    (quantumFactorial_ne_zero A N lo hlo hf)
  let facts (i : ι) : Kˣ := Units.mk0 (quantumFactorial A (orders i))
    (quantumFactorial_ne_zero A N (orders i) (horders i).2 hf)
  let tails (i : ι) : Kˣ := Units.mk0 (quantumTail A lo (orders i-lo))
    (quantumTail_ne_zero A lo (orders i) (horders i).1
      (quantumFactorial_ne_zero A N (orders i) (horders i).2 hf))
  have hfactor : ∀ i ∈ s, facts i = base * tails i := by
    intro i _
    apply Units.ext
    exact quantumFactorial_split A lo (orders i) (horders i).1
  have h := factorial_group_to_tails s facts tails base e hfactor hbalanced
  have hv := congrArg (fun x : Kˣ => (x : K)) h
  simpa [facts, tails] using hv

end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.quantumFactorial_split
#print axioms JonesRec.SkeinUV.quantumFactorial_ne_zero
#print axioms JonesRec.SkeinUV.quantumFactorial_div
#print axioms JonesRec.SkeinUV.quantumFactorial_balanced_group
#print axioms JonesRec.SkeinUV.quantumFactorial_ne_zero_of_powers
