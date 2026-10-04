import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Leading residues at an arbitrary factor, including irreducible quadratic
factors. These are exact divisibility statements, with no sequence or
annihilation hypothesis and no assumption that the factor has a root. -/
namespace JonesRec.Ore.DCurv.LeadingResidue
variable {R : Type*} [CommRing R]

/-- `a` is an exact normalized quotient; `l` records its residue modulo `p`. -/
def Holds (p : R) (v : ℕ) (f l : R) : Prop :=
  ∃ a, f = p ^ v * a ∧ p ∣ a - l

theorem exact (p a : R) (v : ℕ) : Holds p v (p ^ v * a) a :=
  ⟨a, rfl, by simp⟩

theorem lower_bound {p f l : R} {v : ℕ} (h : Holds p v f l) : p ^ v ∣ f := by
  obtain ⟨a, rfl, _⟩ := h
  exact dvd_mul_right _ _

theorem promote {p f l : R} {v : ℕ} (h : Holds p v f l)
    (hl : p ∣ l) : p ^ (v + 1) ∣ f := by
  obtain ⟨a, rfl, ha⟩ := h
  have hpa : p ∣ a := by
    simpa using dvd_add ha hl
  obtain ⟨b, rfl⟩ := hpa
  refine ⟨b, ?_⟩
  rw [pow_succ, mul_assoc]

/-- Terms already one order higher contribute zero to the leading residue. -/
theorem of_high_dvd {p f : R} {v : ℕ} (h : p ^ (v + 1) ∣ f) :
    Holds p v f 0 := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨p * a, ?_, ?_⟩
  · rw [pow_succ, mul_assoc]
  · simp only [sub_zero]
    exact dvd_mul_right _ _

theorem weaken {p f l : R} {b v : ℕ} (h : Holds p v f l) (hb : b ≤ v) :
    Holds p b f (if b = v then l else 0) := by
  by_cases he : b = v
  · subst b
    simpa using h
  · rw [if_neg he]
    exact of_high_dvd ((pow_dvd_pow p (Nat.lt_of_le_of_ne hb he)).trans
      (lower_bound h))

theorem neg {p f l : R} {v : ℕ} (h : Holds p v f l) : Holds p v (-f) (-l) := by
  obtain ⟨a, rfl, ha⟩ := h
  refine ⟨-a, by ring, ?_⟩
  convert dvd_neg.mpr ha using 1 <;> ring

theorem replace {p f l m : R} {v : ℕ} (h : Holds p v f l)
    (hlm : p ∣ l - m) : Holds p v f m := by
  obtain ⟨a, hf, ha⟩ := h
  refine ⟨a, hf, ?_⟩
  convert dvd_add ha hlm using 1 <;> ring

theorem mul {p f g l m : R} {v w : ℕ}
    (hf : Holds p v f l) (hg : Holds p w g m) :
    Holds p (v + w) (f * g) (l * m) := by
  obtain ⟨a, rfl, ha⟩ := hf
  obtain ⟨b, rfl, hb⟩ := hg
  refine ⟨a * b, by rw [pow_add]; ring, ?_⟩
  have h := dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb l)
  convert h using 1 <;> ring

theorem sum {ι : Type*} (s : Finset ι) {p : R} {v : ℕ}
    {f l : ι → R} (h : ∀ i ∈ s, Holds p v (f i) (l i)) :
    Holds p v (∑ i ∈ s, f i) (∑ i ∈ s, l i) := by
  classical
  choose a ha hd using h
  refine ⟨∑ i ∈ s, if hi : i ∈ s then a i hi else 0, ?_, ?_⟩
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [dif_pos hi]
    exact ha i hi
  · rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i hi
    simpa only [dif_pos hi] using hd i hi

/-- At a common lower bound only minimal-cost summands contribute. -/
theorem sum_lowered {ι : Type*} (s : Finset ι) {p : R} {b : ℕ}
    {v : ι → ℕ} {f l : ι → R}
    (h : ∀ i ∈ s, Holds p (v i) (f i) (l i))
    (hb : ∀ i ∈ s, b ≤ v i) :
    Holds p b (∑ i ∈ s, f i) (∑ i ∈ s, if b = v i then l i else 0) :=
  sum s (fun i hi => weaken (h i hi) (hb i hi))

/-- The final residue check raises a shared lower bound by one. -/
theorem sum_promote {ι : Type*} (s : Finset ι) {p : R} {v : ℕ}
    {f l : ι → R} (h : ∀ i ∈ s, Holds p v (f i) (l i))
    (hl : p ∣ ∑ i ∈ s, l i) : p ^ (v + 1) ∣ ∑ i ∈ s, f i :=
  promote (sum s h) hl

end JonesRec.Ore.DCurv.LeadingResidue
#print axioms JonesRec.Ore.DCurv.LeadingResidue.mul
#print axioms JonesRec.Ore.DCurv.LeadingResidue.sum_promote
