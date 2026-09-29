import JonesRec.TL.Tensor.Basic
import JonesRec.TL.Match.Gens

/-!
# The tensor model: the positional cup entrywise

The tensor half of faithfulness of the tensor model. The positional cup `cupP A n i : M K n (n + 2)`
(`TL/Tensor/Basic.lean`) is defined by recursion on `n` (`wrM` of a smaller cup, or the cup at the end); here it
is written out entry by entry, with the top points under a cap at `i` indexed by `Match.skip n i`
(`TL/Match/Gens.lean`), which skips positions `i, i + 1`:

* `cupP_apply`: the entry at `(y, x)` is `U A (y i) (y (i + 1))` when `y` agrees with `x` off the two new strands,
  and `0` otherwise;
* `U_ne_zero_iff`: for `A ≠ 0`, `U A a b ≠ 0` exactly when `a ≠ b`, so a nonzero entry of the cup carries
  different bits on its two new strands;
* `skip_succ_castSucc`, `skip_succ_last`, `skip_comp_snoc`: how `skip` interacts with adding a strand on the
  right (`Fin.snoc`), the step of the recursion.

Only `U_ne_zero_iff` has a hypothesis on `A`.
-/

namespace JonesRec.TLC.Tensor
open JonesRec.TLC.Match

variable {K : Type*} [Field K] (A : K)

/-- `skip` commutes with the inclusion of the first `n` strands into `n + 1`. -/
theorem skip_succ_castSucc (n i : ℕ) (j : Fin n) :
    skip (n + 1) i (Fin.castSucc j) = Fin.castSucc (skip n i j) := by
  ext; simp only [skip, Fin.val_castSucc]; split_ifs <;> simp

/-- The last strand is sent to the last strand. -/
theorem skip_succ_last (n i : ℕ) (hi : i ≤ n) : skip (n + 1) i (Fin.last n) = Fin.last (n + 2) := by
  ext; simp only [skip, Fin.val_last]; split_ifs with h
  · omega
  · simp

/-- Restricting along `skip` commutes with adding a last bit. -/
theorem skip_comp_snoc (n i : ℕ) (hi : i ≤ n) (y : Fin (n + 2) → Fin 2) (c : Fin 2) :
    (fun j => (Fin.snoc y c : Fin (n + 3) → Fin 2) (skip (n + 1) i j)) =
      Fin.snoc (fun j => y (skip n i j)) c := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [skip_succ_last n i hi]; simp
  · rw [skip_succ_castSucc n i]; simp

/-- **The positional cup, entrywise.** The entry of `cupP A n i` at a target string `y` and source string `x` is
the cup tensor `U A` on the two new strands `i, i + 1` if `y` restricts to `x` on the other strands (through
`Match.skip n i`), and `0` otherwise. -/
theorem cupP_apply : ∀ (n i : ℕ) (hi : i ≤ n) (y : Fin (n + 2) → Fin 2) (x : Fin n → Fin 2),
    cupP A n i y x = if (fun j => y (skip n i j)) = x then U A (y ⟨i, by omega⟩) (y ⟨i + 1, by omega⟩) else 0
  | 0, i, hi, y, x => by
    obtain rfl : i = 0 := by omega
    rw [← Fin.snoc_init_self y, ← Fin.snoc_init_self (Fin.init y)]
    show cupEnd A 0 _ x = _
    rw [cupEnd_snoc]
    simp only [show Fin.init (Fin.init y) = x from Subsingleton.elim _ _]
    rfl
  | n + 1, i, hi, y, x => by
    by_cases h : i ≤ n
    · rw [cupP_succ_of_le A n i h, ← Fin.snoc_init_self y, ← Fin.snoc_init_self x, wrM_snoc,
        cupP_apply n i h, skip_comp_snoc n i h]
      have e0 : (Fin.snoc (Fin.init y) (y (Fin.last (n + 2))) : Fin (n + 3) → Fin 2) ⟨i, by omega⟩ =
          Fin.init y ⟨i, by omega⟩ := by
        rw [show (⟨i, by omega⟩ : Fin (n + 3)) = Fin.castSucc ⟨i, by omega⟩ from rfl, Fin.snoc_castSucc]
      have e1 : (Fin.snoc (Fin.init y) (y (Fin.last (n + 2))) : Fin (n + 3) → Fin 2) ⟨i + 1, by omega⟩ =
          Fin.init y ⟨i + 1, by omega⟩ := by
        rw [show (⟨i + 1, by omega⟩ : Fin (n + 3)) = Fin.castSucc ⟨i + 1, by omega⟩ from rfl, Fin.snoc_castSucc]
      rw [e0, e1]
      by_cases hc : y (Fin.last (n + 2)) = x (Fin.last n) <;> by_cases hf : (fun j => Fin.init y (skip n i j)) = Fin.init x <;>
        simp [hc, hf]
      all_goals intro he
      all_goals first
        | exact absurd (by rw [← he]; simp) hf
        | exact absurd (by rw [← he]; simp) hc
    · obtain rfl : i = n + 1 := by omega
      rw [cupP_of_ge A (n + 1) (n + 1) le_rfl, ← Fin.snoc_init_self y, ← Fin.snoc_init_self (Fin.init y),
        cupEnd_snoc]
      have hs : (fun j => (Fin.snoc (Fin.snoc (Fin.init (Fin.init y)) (Fin.init y (Fin.last (n + 1))) :
          Fin (n + 2) → Fin 2) (y (Fin.last (n + 2))) : Fin (n + 3) → Fin 2) (skip (n + 1) (n + 1) j)) =
          Fin.init (Fin.init y) := by
        funext j
        have : skip (n + 1) (n + 1) j = Fin.castSucc (Fin.castSucc j) := by
          ext; simp [skip, j.isLt]
        rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [hs]
      have e0 : (Fin.snoc (Fin.snoc (Fin.init (Fin.init y)) (Fin.init y (Fin.last (n + 1))) :
          Fin (n + 2) → Fin 2) (y (Fin.last (n + 2))) : Fin (n + 3) → Fin 2) ⟨n + 1, by omega⟩ =
          Fin.init y (Fin.last (n + 1)) := by
        rw [show (⟨n + 1, by omega⟩ : Fin (n + 3)) = Fin.castSucc (Fin.last (n + 1)) from rfl,
          Fin.snoc_castSucc, Fin.snoc_last]
      have e1 : (Fin.snoc (Fin.snoc (Fin.init (Fin.init y)) (Fin.init y (Fin.last (n + 1))) :
          Fin (n + 2) → Fin 2) (y (Fin.last (n + 2))) : Fin (n + 3) → Fin 2) ⟨n + 1 + 1, by omega⟩ =
          y (Fin.last (n + 2)) := by
        rw [show (⟨n + 1 + 1, by omega⟩ : Fin (n + 3)) = Fin.last (n + 2) from rfl, Fin.snoc_last]
      rw [e0, e1]

/-- `U a b ≠ 0` iff `a ≠ b`. -/
theorem U_ne_zero_iff (hA : A ≠ 0) (a b : Fin 2) : U A a b ≠ 0 ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> simp [U, hA]

end JonesRec.TLC.Tensor

#print axioms JonesRec.TLC.Tensor.cupP_apply
#print axioms JonesRec.TLC.Tensor.U_ne_zero_iff
