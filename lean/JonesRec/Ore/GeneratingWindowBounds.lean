import JonesRec.Ore.BoundedKernelWindow
import JonesRec.Holonomic.GeneratingTower

/-! Degree-preserving generating-variable extraction and the final E-order.
The coefficient convention remains ℚ[Q][q], with q the outer variable. -/
namespace JonesRec.Ore
open Polynomial
noncomputable section

/-- A fixed polynomial degree budget is an additive subgroup, so integer
linear combinations from Taylor extraction preserve the budget. -/
def degreeBand (R : Type*) [CommRing R] (B : ℕ) : AddSubgroup R[X] where
  carrier := {p | p.natDegree ≤ B}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    exact (Polynomial.natDegree_add_le p q).trans (max_le hp hq)
  neg_mem' := by
    intro p hp
    change (-p).natDegree ≤ B
    change p.natDegree ≤ B at hp
    simpa only [Polynomial.natDegree_neg] using hp

/-- Lift an additive coefficient band through one generating variable. -/
def polynomialBand {R : Type*} [CommRing R] (B : AddSubgroup R) :
    AddSubgroup R[X] where
  carrier := {p | ∀ k, p.coeff k ∈ B}
  zero_mem' := by intro k; simp
  add_mem' := by intro p q hp hq k; simpa using B.add_mem (hp k) (hq k)
  neg_mem' := by intro p hp k; simpa using B.neg_mem (hp k)

/-- A coefficient band under any finite number of generating variables. -/
def towerBand {R : Type*} [CommRing R] (B : AddSubgroup R) :
    (r : ℕ) → AddSubgroup (Holonomic.PolyTower.ring R r)
  | 0 => B
  | r + 1 => polynomialBand (towerBand B r)

/-- Uniformly eliminate every generating variable while preserving the
coefficient band. The number of variables and the sequence are arbitrary. -/
theorem exists_uniform_tower_relation_mem
    {R S α ι : Type*} [CommRing R] [CommRing S]
    (I : Finset ι) (specialize : α → R →+* S) (r : ℕ)
    (p : ι → Holonomic.PolyTower.ring R r)
    (f : α → ι → Holonomic.PolyTower.ring S r)
    (B : AddSubgroup R) (hB : ∀ i ∈ I, p i ∈ towerBand B r)
    (hp : ∃ i ∈ I, p i ≠ 0)
    (hrel : ∀ n, ∑ i ∈ I, Holonomic.PolyTower.map (specialize n) r (p i) * f n i = 0) :
    ∃ c : ι → R, (∃ i ∈ I, c i ≠ 0) ∧ (∀ i ∈ I, c i ∈ B) ∧
      ∀ n, ∑ i ∈ I, specialize n (c i) * Holonomic.PolyTower.evalOnes r (f n i) = 0 := by
  induction r with
  | zero => exact ⟨p, hp, hB, hrel⟩
  | succ r ih =>
    obtain ⟨c, hc, hcB, he⟩ := Holonomic.exists_uniform_eval_one_relation_mem
      I p (fun n => Holonomic.PolyTower.map (specialize n) r) f
      (towerBand B r) (fun i hi => hB i hi) hp hrel
    exact ih c (fun n i => (f n i).eval 1) hcB hc he

/-- The largest nonzero E coefficient is selected internally. A bounded
nonzero coefficient family need not have its last supplied entry nonzero. -/
theorem polynomialBounds_of_nonzero_bounded_family
    (u : ℕ → RatFunc ℚ) (onset B d : ℕ) (a : ℕ → ℚ[X][X])
    (ha : ∃ i ≤ d, a i ≠ 0)
    (hdeg : ∀ i ≤ d, (a i).natDegree ≤ B)
    (hrec : ∀ n, onset ≤ n →
      ∑ i ∈ Finset.range (d + 1), specializeQRat n (a i) * u (n + i) = 0) :
    HasPolynomialRecurrenceBounds u onset B d := by
  classical
  let s := (Finset.range (d + 1)).filter (fun i => a i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i, hi, hai⟩ := ha
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hai⟩⟩
  let r := s.max' hs
  have hrm := Finset.mem_filter.mp (s.max'_mem hs)
  have hrd : r ≤ d := by have := Finset.mem_range.mp hrm.1; omega
  refine ⟨r, hrd, a, hrm.2, hdeg r hrd, ?_⟩
  intro n hn
  have heq : (∑ i ∈ Finset.range (r + 1), specializeQRat n (a i) * u (n + i)) =
      ∑ i ∈ Finset.range (d + 1), specializeQRat n (a i) * u (n + i) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hir
    have hiz : a i = 0 := by
      by_contra hai
      have his : i ∈ s := Finset.mem_filter.mpr ⟨hi, hai⟩
      have hle : i ≤ r := s.le_max' i his
      exact hir (Finset.mem_range.mpr (by omega))
    simp [hiz]
  rw [heq]
  exact hrec n hn

/-- A bounded generating-polynomial identity yields polynomial recurrence
bounds. Taylor extraction survives specialization uniformly in n, preserves
the q-degree budget, and the true leading E index is selected internally. -/
theorem polynomialBounds_of_generating_relation
    (u : ℕ → RatFunc ℚ) (onset B d r : ℕ)
    (p : ℕ → Holonomic.PolyTower.ring ℚ[X][X] r)
    (f : ℕ → ℕ → Holonomic.PolyTower.ring (RatFunc ℚ) r)
    (hp : ∃ i ∈ Finset.range (d + 1), p i ≠ 0)
    (hB : ∀ i ∈ Finset.range (d + 1), p i ∈ towerBand (degreeBand ℚ[X] B) r)
    (hrel : ∀ n, onset ≤ n → ∑ i ∈ Finset.range (d + 1),
      Holonomic.PolyTower.map (specializeQRat n) r (p i) * f n i = 0)
    (hvalue : ∀ n, onset ≤ n → ∀ i ≤ d,
      Holonomic.PolyTower.evalOnes r (f n i) = u (n + i)) :
    HasPolynomialRecurrenceBounds u onset B d := by
  obtain ⟨c, hc, hcB, he⟩ := exists_uniform_tower_relation_mem
    (Finset.range (d + 1)) (fun n : {n : ℕ // onset ≤ n} => specializeQRat n.val)
    r p (fun n => f n.val) (degreeBand ℚ[X] B) hB hp (fun n => hrel n.val n.property)
  apply polynomialBounds_of_nonzero_bounded_family u onset B d c
  · obtain ⟨i, hi, hci⟩ := hc
    exact ⟨i, by have := Finset.mem_range.mp hi; omega, hci⟩
  · intro i hi
    exact hcB i (Finset.mem_range.mpr (by omega))
  · intro n hn
    have h := he ⟨n, hn⟩
    convert h using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hvalue n hn i (by have := Finset.mem_range.mp hi; omega)]

/-- Finite-window consequence of the bounded generating identity. -/
theorem zero_of_generating_relation
    (u : ℕ → RatFunc ℚ) (onset B d r : ℕ)
    (p : ℕ → Holonomic.PolyTower.ring ℚ[X][X] r)
    (f : ℕ → ℕ → Holonomic.PolyTower.ring (RatFunc ℚ) r)
    (hp : ∃ i ∈ Finset.range (d + 1), p i ≠ 0)
    (hB : ∀ i ∈ Finset.range (d + 1), p i ∈ towerBand (degreeBand ℚ[X] B) r)
    (hrel : ∀ n, onset ≤ n → ∑ i ∈ Finset.range (d + 1),
      Holonomic.PolyTower.map (specializeQRat n) r (p i) * f n i = 0)
    (hvalue : ∀ n, onset ≤ n → ∀ i ≤ d,
      Holonomic.PolyTower.evalOnes r (f n i) = u (n + i))
    (hw : ∀ n < max onset (B + 1) + d, u n = 0) : ∀ n, u n = 0 :=
  zero_of_polynomial_recurrence_bounds
    (polynomialBounds_of_generating_relation u onset B d r p f hp hB hrel hvalue) hw

end
end JonesRec.Ore
