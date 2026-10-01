import JonesRec.Holonomic.FactorialRecipe
import JonesRec.Holonomic.NumeratorBoundarySupport

/-! Compile affine inequality and equality guards into actual mixed factorial
recipes. These identities retain their values on support walls. -/
namespace JonesRec.Holonomic.FactorialRecipe
open QSeries
variable {K : Type*} [Field K] {r : ℕ}
noncomputable section

theorem factorialZ_mul_rf (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0) (m : ℤ) :
    factorialZ v m * rf v m = if 0 ≤ m then 1 else 0 := by
  by_cases hm : 0 ≤ m
  · have hf := (factorialZ_ne_zero_iff v hq m).mpr hm
    have hf' : qfac v m.toNat ≠ 0 := by
      simpa [factorialZ, not_lt.mpr hm] using hf
    simp [factorialZ, rf, not_lt.mpr hm, hm, hf']
  · simp [factorialZ, rf, show m < 0 by omega, hm]

def nonnegative (a : AffineIndex r) : Data r := ⟨constant 0,[a],[a]⟩

theorem nonnegative_compiled (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0) (a : AffineIndex r) (n : Index r) :
    compiled v (nonnegative a) n = if 0 ≤ a.eval n then 1 else 0 := by
  rw [compiled_eq_value]
  simpa [nonnegative, value] using factorialZ_mul_rf v hq (a.eval n)

def inequalities (atoms : List (AffineIndex r)) : Data r :=
  product (atoms.map nonnegative)

theorem inequalities_compiled (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (atoms : List (AffineIndex r)) (n : Index r) :
    compiled v (inequalities atoms) n =
      if ∀ a ∈ atoms, 0 ≤ a.eval n then 1 else 0 := by
  rw [inequalities, product_compiled]
  simp only [List.map_map]
  induction atoms with
  | nil => simp
  | cons a atoms ih =>
    by_cases ha : 0 ≤ a.eval n <;> simp [ha, ih, nonnegative_compiled v hq]

def negate (a : AffineIndex r) : AffineIndex r :=
  ⟨-a.constant, fun i => -a.coeff i⟩

@[simp] theorem negate_eval (a : AffineIndex r) (n : Index r) :
    (negate a).eval n = -a.eval n := by
  simp [negate, AffineIndex.eval, AffineIndex.linear, neg_mul, Finset.sum_neg_distrib,
    add_comm]

def equality (a : AffineIndex r) : Data r := inequalities [a,negate a]

theorem equality_compiled (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0) (a : AffineIndex r) (n : Index r) :
    compiled v (equality a) n = if a.eval n = 0 then 1 else 0 := by
  rw [equality, inequalities_compiled v hq]
  have he : (∀ b ∈ [a,negate a], 0 ≤ b.eval n) ↔ a.eval n = 0 := by
    constructor
    · intro h
      have h1 := h a (by simp)
      have h2 := h (negate a) (by simp)
      rw [negate_eval] at h2
      omega
    · intro h b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> simp [h]
  simp only [he]

/-- Guarding an already constructed recipe produces another concrete recipe,
with one numerator/reciprocal atom pair per inequality. -/
theorem guarded_compiled (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (atoms : List (AffineIndex r)) (D : Data r) (n : Index r) :
    compiled v (mul (inequalities atoms) D) n =
      if ∀ a ∈ atoms, 0 ≤ a.eval n then compiled v D n else 0 := by
  rw [compiled_eq_value, mul_value, ← compiled_eq_value, ← compiled_eq_value,
    inequalities_compiled v hq]
  split <;> simp_all

end
end JonesRec.Holonomic.FactorialRecipe

#print axioms JonesRec.Holonomic.FactorialRecipe.guarded_compiled
#print axioms JonesRec.Holonomic.FactorialRecipe.equality_compiled
