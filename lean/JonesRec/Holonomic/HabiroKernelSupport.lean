import JonesRec.Holonomic.HabiroKernel
import JonesRec.Holonomic.FiniteSummation

/-! The inverse Habiro kernel on the full integer lattice. Both support
walls are retained; cleared shifts remain true on the walls. -/
namespace JonesRec.Holonomic.HabiroKernelSupport
open JonesRec.Ore JonesRec.Ore.HabiroInverse JonesRec.QSeries
open HabiroKernel
noncomputable section
variable {K : Type*} [Field K]

def weight (v : K) (k i : ℤ) : K :=
  if 0 ≤ k ∧ 0 ≤ i then inverseWeight v k.toNat i.toNat else 0

@[simp] theorem weight_nat (v : K) (k i : ℕ) :
    weight v (k : ℤ) (i : ℤ) = inverseWeight v k i := by simp [weight]

theorem weight_negative_k (v : K) (k i : ℤ) (hk : k < 0) : weight v k i = 0 := by
  simp [weight, show ¬0 ≤ k by omega]

theorem weight_negative_i (v : K) (k i : ℤ) (hi : i < 0) : weight v k i = 0 := by
  simp [weight, show ¬0 ≤ i by omega]

theorem weight_above (v : K) (k i : ℤ) (hi : k < i) : weight v k i = 0 := by
  by_cases h : 0 ≤ k ∧ 0 ≤ i
  · rw [weight, if_pos h]
    exact inverseWeight_outside v _ _ (by omega)
  · simp [weight, h]

theorem weight_support (v : K) (k : ℤ) :
    Function.support (weight v k) ⊆ Set.Icc 0 k := by
  intro i hi
  have hn : weight v k i ≠ 0 := hi
  constructor
  · by_contra h
    exact hn (weight_negative_i v k i (by omega))
  · by_contra h
    exact hn (weight_above v k i (by omega))

theorem weight_finiteSupport (v : K) (k : ℤ) : Function.HasFiniteSupport (weight v k) :=
  (Set.finite_Icc 0 k).subset (weight_support v k)

theorem weighted_finiteSupport (v : K) (F : ℤ → K) (k : ℤ) :
    Function.HasFiniteSupport (fun i => weight v k i * F i) :=
  (weight_finiteSupport v k).mul_left F

def nodeInt (q : K) (i : ℤ) : K := q ^ (i+1) + (q ^ (i+1))⁻¹

@[simp] theorem nodeInt_nat (q : K) (i : ℕ) : nodeInt q (i : ℤ) = node q i := by
  unfold nodeInt node
  rw [show (i : ℤ)+1 = ((i+1 : ℕ) : ℤ) by omega, zpow_natCast]

/-- The outer cleared ratio holds on the whole integer lattice, including
the new support point (k,i)=(-1,0). -/
theorem weight_outer_shift (v : K) [QGeneric (v^2)] (k i : ℤ) :
    (nodeInt (v^2) i - nodeInt (v^2) (k+1)) * weight v (k+1) i = weight v k i := by
  by_cases hi : 0 ≤ i
  · by_cases hk : 0 ≤ k
    · lift i to ℕ using hi with i
      lift k to ℕ using hk with k
      rw [show (k : ℤ)+1 = ((k+1 : ℕ) : ℤ) by omega,
        weight_nat, weight_nat, nodeInt_nat, nodeInt_nat]
      exact inverseWeight_outer_shift v k i
    · rw [weight_negative_k v k i (by omega)]
      by_cases he : k = -1
      · subst k
        by_cases hz : i = 0
        · subst i; simp
        · rw [weight_above v (k := -1+1) i (by omega), mul_zero]
      · rw [weight_negative_k v (k+1) i (by omega), mul_zero]
  · rw [weight_negative_i v (k+1) i (by omega), weight_negative_i v k i (by omega), mul_zero]

/-- The inner cleared ratio includes the lower wall i=-1 and upper wall
i=k. This is the identity usable by integer-lattice summation. -/
theorem weight_inner_shift (v : K) [QGeneric (v^2)] (k i : ℤ) :
    qn v (i+1) * qn v (2*i+2) * qn v (k+i+3) * weight v k (i+1) =
      -(qn v (i+2) * qn v (2*i+4) * qn v (k-i) * weight v k i) := by
  by_cases hk : 0 ≤ k
  · by_cases hi : 0 ≤ i
    · lift k to ℕ using hk with k
      lift i to ℕ using hi with i
      rw [show (i : ℤ)+1 = ((i+1 : ℕ) : ℤ) by omega, weight_nat, weight_nat]
      simpa only [Nat.cast_add, Nat.cast_one] using inverseWeight_inner_shift v k i
    · rw [weight_negative_i v k i (by omega), mul_zero, neg_zero]
      by_cases he : i = -1
      · subst i; simp
      · rw [weight_negative_i v k (i+1) (by omega), mul_zero]
  · rw [weight_negative_k v k (i+1) (by omega), weight_negative_k v k i (by omega)]
    simp

/-- The integer-lattice finite sum is exactly the natural-index inverse
source, rather than an independent sequence definition. -/
theorem finsum_weight (v : K) (F : ℤ → K) (k : ℕ) :
    (∑ᶠ i : ℤ, weight v (k : ℤ) i * F i) =
      ∑ i ∈ Finset.range (k+1), inverseWeight v k i * F (i : ℤ) := by
  classical
  have hs : Function.support (fun i : ℤ => weight v (k : ℤ) i * F i) ⊆
      ((Finset.range (k+1)).image (fun i : ℕ => (i : ℤ)) : Set ℤ) := by
    intro i hi
    have hn : weight v (k : ℤ) i ≠ 0 := (mul_ne_zero_iff.mp hi).1
    have hb := weight_support v (k : ℤ) hn
    change 0 ≤ i ∧ i ≤ (k : ℤ) at hb
    apply Finset.mem_image.mpr
    refine ⟨i.toNat, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [weight_nat]
  · intro i hi j hj he
    change (i : ℤ) = (j : ℤ) at he
    omega

/-- Proper integer-lattice summation source for every triangular inverse.
Finite support and both shift identities above apply to this exact source. -/
theorem inverse_source_finsum (v : K) [QGeneric (v^2)] (F : ℕ → K) (k : ℕ) :
    coefficients (node (v^2)) F k =
      ∑ᶠ i : ℤ, weight v (k : ℤ) i * F i.toNat := by
  rw [finsum_weight, inverse_source_proper]
  simp

def latticeWeight (v : K) : Seq 2 K := fun n => weight v (n 0) (n 1)

theorem latticeWeight_outer (v : K) [QGeneric (v^2)] :
    ShiftIdentity (latticeWeight v) (Pi.single 0 1)
      (fun n => nodeInt (v^2) (n 1) - nodeInt (v^2) (n 0+1)) (fun _ => 1) := by
  intro n
  simpa [latticeWeight, Pi.single_apply] using weight_outer_shift v (n 0) (n 1)

theorem latticeWeight_inner (v : K) [QGeneric (v^2)] :
    ShiftIdentity (latticeWeight v) (Pi.single 1 1)
      (fun n => qn v (n 1+1) * qn v (2*n 1+2) * qn v (n 0+n 1+3))
      (fun n => -(qn v (n 1+2) * qn v (2*n 1+4) * qn v (n 0-n 1))) := by
  intro n
  simpa [latticeWeight, Pi.single_apply, neg_mul] using weight_inner_shift v (n 0) (n 1)

#print axioms weight_outer_shift
#print axioms weight_inner_shift
#print axioms inverse_source_finsum

end
end JonesRec.Holonomic.HabiroKernelSupport
