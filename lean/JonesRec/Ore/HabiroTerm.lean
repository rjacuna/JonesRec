import Mathlib

/-! Total product presentation of the Habiro kernel. No division by a term
that can vanish at the moving boundary is used in the shift laws. -/
namespace JonesRec.Ore.HabiroTerm
variable {K : Type*} [Field K]

def up (q x : K) (k : ℕ) : K :=
  ∏ j ∈ Finset.range k, (1 - q ^ (j + 1) * x)
def down (q x : K) (k : ℕ) : K :=
  ∏ j ∈ Finset.range k, (q ^ (j + 1) - x)
def denom (q : K) (k : ℕ) : K :=
  ∏ j ∈ Finset.range k, q ^ (j + 1)
def term (q x : K) (k : ℕ) : K := up q x k * down q x k / (x ^ k * denom q k)

theorem prod_slide (f : ℕ → K) (k : ℕ) :
    f k * (∏ j ∈ Finset.range k, f j) =
      f 0 * (∏ j ∈ Finset.range k, f (j + 1)) := by
  have h := Finset.prod_range_succ' f k
  rw [Finset.prod_range_succ] at h
  calc
    _ = (∏ j ∈ Finset.range k, f j) * f k := mul_comm _ _
    _ = _ := by rw [h]; ring

theorem up_shift (q x : K) (k : ℕ) :
    (1 - q * x) * up q (q * x) k = (1 - q ^ (k + 1) * x) * up q x k := by
  have h := prod_slide (fun j => 1 - q ^ (j + 1) * x) k
  simp only [Nat.zero_add, pow_one] at h
  unfold up
  rw [h]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [pow_succ]
  ring

theorem down_shift (q x : K) (k : ℕ) :
    (q ^ k - x) * down q (q * x) k = q ^ k * (1 - x) * down q x k := by
  have h := prod_slide (fun j => q ^ j - x) k
  simp only [pow_zero] at h
  have hd : down q (q * x) k = q ^ k * (∏ j ∈ Finset.range k, (q ^ j - x)) := by
    unfold down
    calc
      _ = ∏ j ∈ Finset.range k, q * (q ^ j - x) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [pow_succ]
        ring
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  rw [hd]
  calc
    _ = q ^ k * ((q ^ k - x) * ∏ j ∈ Finset.range k, (q ^ j - x)) := by ring
    _ = _ := by rw [h]; unfold down; ring

theorem denom_ne_zero {q : K} (hq : q ≠ 0) (k : ℕ) : denom q k ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (by intro j hj; exact pow_ne_zero _ hq)

theorem term_shift_cleared {q x : K} (hq : q ≠ 0) (hx : x ≠ 0) (k : ℕ) :
    (q ^ k - x) * (1 - q * x) * term q (q * x) k =
      (1 - x) * (1 - q ^ (k + 1) * x) * term q x k := by
  have h : (q ^ k - x) * (1 - q * x) * (up q (q * x) k * down q (q * x) k) =
      q ^ k * (1 - x) * (1 - q ^ (k + 1) * x) * (up q x k * down q x k) := by
    calc
      _ = ((1 - q * x) * up q (q * x) k) * ((q ^ k - x) * down q (q * x) k) := by ring
      _ = _ := by rw [up_shift, down_shift]; ring
  unfold term
  rw [mul_pow]
  have hd := denom_ne_zero hq k
  field_simp
  simp only [mul_comm q x] at h
  linear_combination h

@[simp] theorem term_zero (q x : K) : term q x 0 = 1 := by
  simp [term,up,down,denom]

theorem term_step {q x : K} (hq : q ≠ 0) (hx : x ≠ 0) (k : ℕ) :
    term q x (k + 1) = (x + x⁻¹ - q ^ (k + 1) - (q ^ (k + 1))⁻¹) * term q x k := by
  simp only [term,up,down,denom,Finset.prod_range_succ,pow_succ]
  have hd := denom_ne_zero hq k
  unfold denom at hd
  field_simp
  <;> ring

theorem term_support {q : K} (N k : ℕ) (hN : 0 < N) (hk : N ≤ k) :
    term q (q ^ N) k = 0 := by
  have hd : down q (q ^ N) k = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (show N - 1 < k by omega))
    simp [show N - 1 + 1 = N by omega]
  simp [term,hd]

def sum (q : K) (N : ℕ) : K := ∑ k ∈ Finset.range N, term q (q ^ N) k

theorem sum_extend (q : K) (N B : ℕ) (hN : 0 < N) (hB : N ≤ B) :
    sum q N = ∑ k ∈ Finset.range B, term q (q ^ N) k := by
  unfold sum
  apply Finset.sum_subset (Finset.range_mono hB)
  intro k hk hnot
  apply term_support N k hN
  simpa using hnot

#print axioms term_shift_cleared
#print axioms term_support
end JonesRec.Ore.HabiroTerm
