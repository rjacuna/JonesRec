import JonesRec.TL.Tensor.Basic

/-!
# The tensor model, III: the morphisms

`Gen A n m x` says `x` is a diagram map: an identity, an end cup or cap, or obtained from diagram maps by `wrM` or
by composition. `HomS A n m` is their `K`-span — the maps from `n` strands to `m` strands the Temperley–Lieb
generators reach. (Background, neither proved nor used: `HomS A n n` is the image of the Temperley–Lieb algebra
`TL_n` in `End (V^{⊗n})`, and for generic `A` it is `TL_n` itself.) It is closed under composition and `wrM`, and
contains every positional cup and cap.
-/

namespace JonesRec
namespace TLC
namespace Tensor

variable {K : Type*} [Field K] (A : K)

/-- The diagram maps. -/
inductive Gen : ∀ n m : ℕ, M K n m → Prop
  | id (n : ℕ) : Gen n n 1
  | cup (n : ℕ) : Gen n (n + 2) (cupEnd A n)
  | cap (n : ℕ) : Gen (n + 2) n (capEnd A n)
  | wr {n m : ℕ} {x : M K n m} : Gen n m x → Gen (n + 1) (m + 1) (wrM x)
  | comp {n m k : ℕ} {x : M K m k} {y : M K n m} : Gen m k x → Gen n m y → Gen n k (x * y)

/-- The morphisms from `n` strands to `m` strands: the span of the diagram maps. -/
def HomS (n m : ℕ) : Submodule K (M K n m) := Submodule.span K {x | Gen A n m x}

theorem one_mem (n : ℕ) : (1 : M K n n) ∈ HomS A n n := Submodule.subset_span (Gen.id n)

theorem cupP_mem (n i : ℕ) : cupP A n i ∈ HomS A n (n + 2) := by
  apply Submodule.subset_span
  induction n with
  | zero => exact Gen.cup 0
  | succ n ih =>
    by_cases h : i ≤ n
    · rw [cupP_succ_of_le A n i h]; exact Gen.wr ih
    · rw [cupP_of_ge A (n + 1) i (by omega)]; exact Gen.cup (n + 1)

theorem capP_mem (n i : ℕ) : capP A n i ∈ HomS A (n + 2) n := by
  apply Submodule.subset_span
  induction n with
  | zero => exact Gen.cap 0
  | succ n ih =>
    by_cases h : i ≤ n
    · rw [capP_succ_of_le A n i h]; exact Gen.wr ih
    · rw [capP_of_ge A (n + 1) i (by omega)]; exact Gen.cap (n + 1)

theorem mul_mem_HomS {n m k : ℕ} {x : M K m k} {y : M K n m} (hx : x ∈ HomS A m k) (hy : y ∈ HomS A n m) :
    x * y ∈ HomS A n k := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (Gen.comp hx hy)
    | zero => simp
    | add y z _ _ hy hz => rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x z _ _ hx hz => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

theorem wrM_mem_HomS {n m : ℕ} {x : M K n m} (hx : x ∈ HomS A n m) : wrM x ∈ HomS A (n + 1) (m + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Gen.wr hx)
  | zero => rw [wrM_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [wrM_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [wrM_smul]; exact Submodule.smul_mem _ c hx

end Tensor
end TLC
end JonesRec
