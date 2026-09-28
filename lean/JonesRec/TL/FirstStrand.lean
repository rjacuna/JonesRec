import JonesRec.TL.Cat
import JonesRec.TL.JWExt
import JonesRec.TL.Kappa

/-!
# Wenzl's recursion on the first strand of a block

Wenzl's recursion (`JW.f_add_two`) peels the LAST strand of a Jones–Wenzl idempotent:
`f (b + 2) = f (b + 1) - (Δ b / Δ (b + 1)) • f (b + 1) e_{b+1} f (b + 1)`. The key computation of the theta
recursion (`Key.lean`) lands a cap on the strands `a + 1, a + 2` of `f_{a+1} ⊗ f_{b+1}`, that is on the last strand
of the first block and on the FIRST strand of the second block, so it needs the mirror-image recursion for the
block idempotent `fsh N k (b + 2)`: in terms of the block on the `b + 1` strands after strand `k + 1` and the
cap–cup `e (k + 1)` (`fsh_first`).

The route is the one of `JWExt.lean`: the Temperley–Lieb structure of the block reflected end to end
(`JW.TL.refl`) has the same relations, so `JW.f` of the reflected structure satisfies Wenzl's recursion with the
strands read from the right, and by uniqueness (`JW.f_refl_eq_shift`) it IS the standard idempotent of the block
after the reflected first strand (`f_tlRefl`). Unwinding `JW.f_add_two` in the reflected structure is then
`fsh_first`; `f_first` is its instance `k = 0`.

The last two lemmas restate both recursions uniformly in the number of strands with the coefficient
`rho` of `Kappa.lean` (`rho 0 = 0`, `rho (k + 1) = Δ k / Δ (k + 1)`): at `a = 0` the Wenzl term is absent
(`e _ 0 = 0` and `rho 0 = 0` agree), so no case split is needed downstream.
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### The block after strand `0` is the idempotent on the first strands -/

/-- `f N m` is the block idempotent after strand `0`. -/
theorem f_eq_fsh_zero (N m : ℕ) : T.f N m = T.fsh N 0 m :=
  JW.f_congr (T.tl N) (T.tlShift N 0) rfl m fun i _ _ => by
    show T.e N i = T.e N (0 + i); rw [Nat.zero_add]

/-! ### The reflected recursion of a block -/

/-- The reflected recursion on the block of `m + j` strands after strand `k` builds the standard idempotent on the
`m` strands after strand `k + j`. -/
theorem f_tlRefl (N k m j : ℕ) (hN : k + (m + j) ≤ N) (hΔ : JW.Good (T.tl N) m) :
    JW.f ((T.tlShift N k).refl (m + j)) m = T.fsh N (k + j) m := by
  rw [JW.f_refl_eq_shift (T.tlShift N k) m j (by show m + j ≤ N - k; omega) hΔ]
  exact JW.f_congr ((T.tlShift N k).shift j) (T.tlShift N (k + j)) rfl m fun i _ _ => by
    show T.e N (k + (j + i)) = T.e N (k + j + i); rw [Nat.add_assoc]

/-- **The first-strand recursion**: the block idempotent on `b + 2` strands after strand `k` is Wenzl's recursion on
its FIRST strand, in terms of the block on the `b + 1` strands after strand `k + 1` and the cap–cup `e (k + 1)`. -/
theorem fsh_first (N k b : ℕ) (hN : k + (b + 2) ≤ N) (hΔ : JW.Good (T.tl N) (b + 2)) :
    T.fsh N k (b + 2) = T.fsh N (k + 1) (b + 1) - (JW.Δ T.δ b / JW.Δ T.δ (b + 1)) •
      (T.fsh N (k + 1) (b + 1) * T.e N (k + 1) * T.fsh N (k + 1) (b + 1)) := by
  have h0 : JW.f ((T.tlShift N k).refl (b + 2)) (b + 2) = T.fsh N k (b + 2) :=
    T.f_tlRefl N k (b + 2) 0 (by omega) hΔ
  have h1 : JW.f ((T.tlShift N k).refl (b + 2)) (b + 1) = T.fsh N (k + 1) (b + 1) :=
    T.f_tlRefl N k (b + 1) 1 (by omega) (hΔ.mono _ (by omega))
  rw [← h0, JW.f_add_two, h1, JW.TL.refl_e, JW.TL.refl_δ, tlShift_e, tlShift_δ,
    show b + 2 - (b + 1) = 1 by omega]

/-- The same, for the idempotent on the first `b + 2` strands (`k = 0`). -/
theorem f_first (N b : ℕ) (hN : b + 2 ≤ N) (hΔ : JW.Good (T.tl N) (b + 2)) :
    T.f N (b + 2) = T.fsh N 1 (b + 1) - (JW.Δ T.δ b / JW.Δ T.δ (b + 1)) •
      (T.fsh N 1 (b + 1) * T.e N 1 * T.fsh N 1 (b + 1)) := by
  rw [T.f_eq_fsh_zero, T.fsh_first N 0 b (by omega) hΔ, Nat.zero_add]

/-! ### Both recursions, uniformly, with the coefficient `rho` -/

/-- Wenzl on the last strand, uniformly in `a` (`rho 0 = 0`, `e _ 0 = 0`). -/
theorem f_succ_rho (N a : ℕ) : T.f N (a + 1) = T.f N a - rho T.δ a • (T.f N a * T.e N a * T.f N a) := by
  match a with
  | 0 => simp [rho]
  | a + 1 => exact JW.f_add_two (T.tl N) a

/-- Wenzl on the first strand of a block, uniformly in `b`. -/
theorem fsh_succ_rho (N k b : ℕ) (hN : k + (b + 1) ≤ N) (hΔ : JW.Good (T.tl N) (b + 1)) :
    T.fsh N k (b + 1) = T.fsh N (k + 1) b - rho T.δ b • (T.fsh N (k + 1) b * T.e N (k + 1) * T.fsh N (k + 1) b) := by
  match b with
  | 0 => simp [rho]
  | b + 1 => exact T.fsh_first N k b hN hΔ

end TLCat
end TLC
end JonesRec

-- No `sorry`: each prints only Lean's three standard axioms (or fewer).
#print axioms JonesRec.TLC.TLCat.fsh_first
#print axioms JonesRec.TLC.TLCat.fsh_succ_rho
