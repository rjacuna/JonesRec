import JonesRec.TL.Tensor.Basic

/-!
# The tensor model, II: the planar relations

Every relation is proved at the last position (`loop_base`, `zig_base`, `zag_base`: `C U = U C = 1` and
`∑ C_ab U_ab = loopVal`), plus the one interchange law "the end generator slides past `wr (wr X)`"
(`capEnd_wr2`, `wr2_cupEnd`); the positional statements follow by induction on `n` through the recursion
`cupP (n + 1) i = wrM (cupP n i)` and the functoriality of `wrM`. Only `zig`/`zag` need `A ≠ 0`.
-/

namespace JonesRec
namespace TLC
namespace Tensor

variable {K : Type*} [Field K] (A : K)

/-! ### Base cases: loop, zig, zag on the last strands; the end generator slides past anything -/

theorem loop_base (n : ℕ) : capEnd A n * cupEnd A n = loopVal A • (1 : M K n n) := by
  ext f g
  simp only [Matrix.mul_apply, sum_snoc, capEnd_snoc, cupEnd_snoc, Matrix.smul_apply, Matrix.one_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', Fin.sum_univ_two, U, C, loopVal]
  split_ifs <;> ring

theorem zig_base (hA : A ≠ 0) (n : ℕ) : wrM (capEnd A n) * cupEnd A (n + 1) = (1 : M K (n + 1) (n + 1)) := by
  apply ext_snoc
  intro f a g b
  simp only [Matrix.mul_apply, sum_snoc, wrM_snoc, cupEnd_snoc, capEnd_snoc, Matrix.one_apply, Fin.snoc_inj]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Fin.sum_univ_two, U, C]
  fin_cases a <;> fin_cases b <;> simp [hA]

theorem zag_base (hA : A ≠ 0) (n : ℕ) : capEnd A (n + 1) * wrM (cupEnd A n) = (1 : M K (n + 1) (n + 1)) := by
  apply ext_snoc
  intro f a g b
  simp only [Matrix.mul_apply, sum_snoc, wrM_snoc, cupEnd_snoc, capEnd_snoc, Matrix.one_apply, Fin.snoc_inj]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', Fin.sum_univ_two, U, C]
  fin_cases a <;> fin_cases b <;> simp [hA]

/-- The end cap slides past two added strands: `capEnd ∘ (X ⊗ 1 ⊗ 1) = X ∘ capEnd`. -/
theorem capEnd_wr2 {a b : ℕ} (X : M K a b) : capEnd A b * wrM (wrM X) = X * capEnd A a := by
  ext f g
  rw [← Fin.snoc_init_self g, ← Fin.snoc_init_self (Fin.init g)]
  simp only [Matrix.mul_apply, sum_snoc, wrM_snoc, capEnd_snoc]
  simp [mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

/-- The end cup slides past two added strands: `(X ⊗ 1 ⊗ 1) ∘ cupEnd = cupEnd ∘ X`. -/
theorem wr2_cupEnd {a b : ℕ} (X : M K a b) : wrM (wrM X) * cupEnd A a = cupEnd A b * X := by
  ext f g
  rw [← Fin.snoc_init_self f, ← Fin.snoc_init_self (Fin.init f)]
  simp only [Matrix.mul_apply, sum_snoc, wrM_snoc, cupEnd_snoc]
  simp [mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

/-! ### The planar axioms, by induction on `n` -/

theorem loop (n i : ℕ) (h : i ≤ n) : capP A n i * cupP A n i = loopVal A • (1 : M K n n) := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact loop_base A 0
  | succ n ih =>
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · rw [cupP_succ_of_le A n i (by omega), capP_succ_of_le A n i (by omega), ← wrM_mul, ih (by omega),
        wrM_smul, wrM_one]
    · obtain rfl : i = n + 1 := by omega
      rw [cupP_self, capP_self]; exact loop_base A _

theorem zig (hA : A ≠ 0) (n i : ℕ) (h : i ≤ n) :
    capP A (n + 1) i * cupP A (n + 1) (i + 1) = (1 : M K (n + 1) (n + 1)) := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [capP_succ_of_le A 0 0 le_rfl, capP_self, cupP_self]; exact zig_base A hA 0
  | succ n ih =>
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · rw [cupP_succ_of_le A (n + 1) (i + 1) (by omega), capP_succ_of_le A (n + 1) i (by omega), ← wrM_mul,
        ih (by omega), wrM_one]
    · obtain rfl : i = n + 1 := by omega
      rw [capP_succ_of_le A (n + 1) (n + 1) le_rfl, capP_self, cupP_self]; exact zig_base A hA _

theorem zag (hA : A ≠ 0) (n i : ℕ) (h : i ≤ n) :
    capP A (n + 1) (i + 1) * cupP A (n + 1) i = (1 : M K (n + 1) (n + 1)) := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [cupP_succ_of_le A 0 0 le_rfl, cupP_self, capP_self]; exact zag_base A hA 0
  | succ n ih =>
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · rw [cupP_succ_of_le A (n + 1) i (by omega), capP_succ_of_le A (n + 1) (i + 1) (by omega), ← wrM_mul,
        ih (by omega), wrM_one]
    · obtain rfl : i = n + 1 := by omega
      rw [cupP_succ_of_le A (n + 1) (n + 1) le_rfl, capP_self, cupP_self]; exact zag_base A hA _

theorem cap_cap (n i k : ℕ) (h : i + k ≤ n) :
    capP A n i * capP A (n + 2) (i + 2 + k) = capP A n (i + k) * capP A (n + 2) i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    obtain rfl : k = 0 := by omega
    show capP A 0 0 * capP A 2 2 = capP A 0 0 * capP A 2 0
    rw [capP_self, capP_succ_of_le A 1 0 (by omega), capP_succ_of_le A 0 0 le_rfl, capP_self, capEnd_wr2,
      capP_self]
  | succ n ih =>
    rcases Nat.lt_or_ge (i + k) (n + 1) with hlt | hge
    · rw [capP_succ_of_le A n i (by omega), capP_succ_of_le A (n + 2) (i + 2 + k) (by omega),
        capP_succ_of_le A n (i + k) (by omega), capP_succ_of_le A (n + 2) i (by omega), ← wrM_mul, ← wrM_mul,
        ih (by omega)]
    · have hk : i + 2 + k = n + 1 + 2 := by omega
      have hik : i + k = n + 1 := by omega
      rw [hk, hik, capP_self, capP_self, capP_succ_of_le A (n + 2) i (by omega),
        capP_succ_of_le A (n + 1) i (by omega), capEnd_wr2]

theorem cup_cup (n i k : ℕ) (h : i + k ≤ n) :
    cupP A (n + 2) (i + 2 + k) * cupP A n i = cupP A (n + 2) i * cupP A n (i + k) := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    obtain rfl : k = 0 := by omega
    show cupP A 2 2 * cupP A 0 0 = cupP A 2 0 * cupP A 0 0
    rw [cupP_self, cupP_succ_of_le A 1 0 (by omega), cupP_succ_of_le A 0 0 le_rfl, cupP_self, wr2_cupEnd]
  | succ n ih =>
    rcases Nat.lt_or_ge (i + k) (n + 1) with hlt | hge
    · rw [cupP_succ_of_le A n i (by omega), cupP_succ_of_le A (n + 2) (i + 2 + k) (by omega),
        cupP_succ_of_le A n (i + k) (by omega), cupP_succ_of_le A (n + 2) i (by omega), ← wrM_mul, ← wrM_mul,
        ih (by omega)]
    · have hk : i + 2 + k = n + 1 + 2 := by omega
      have hik : i + k = n + 1 := by omega
      rw [hk, hik, cupP_self, cupP_self, cupP_succ_of_le A (n + 2) i (by omega),
        cupP_succ_of_le A (n + 1) i (by omega), wr2_cupEnd]

theorem cap_cup (n i k : ℕ) (h : i + k ≤ n) :
    capP A (n + 2) (i + 2 + k) * cupP A (n + 2) i = cupP A n i * capP A n (i + k) := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    obtain rfl : k = 0 := by omega
    show capP A 2 2 * cupP A 2 0 = cupP A 0 0 * capP A 0 0
    rw [capP_self, cupP_succ_of_le A 1 0 (by omega), cupP_succ_of_le A 0 0 le_rfl, cupP_self, capP_self,
      capEnd_wr2]
  | succ n ih =>
    rcases Nat.lt_or_ge (i + k) (n + 1) with hlt | hge
    · rw [cupP_succ_of_le A n i (by omega), capP_succ_of_le A (n + 2) (i + 2 + k) (by omega),
        capP_succ_of_le A n (i + k) (by omega), cupP_succ_of_le A (n + 2) i (by omega), ← wrM_mul, ← wrM_mul,
        ih (by omega)]
    · have hk : i + 2 + k = n + 1 + 2 := by omega
      have hik : i + k = n + 1 := by omega
      rw [hk, hik, capP_self, capP_self, cupP_succ_of_le A (n + 2) i (by omega),
        cupP_succ_of_le A (n + 1) i (by omega), capEnd_wr2]

theorem cup_cap (n i k : ℕ) (h : i + k ≤ n) :
    capP A (n + 2) i * cupP A (n + 2) (i + 2 + k) = cupP A n (i + k) * capP A n i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    obtain rfl : k = 0 := by omega
    show capP A 2 0 * cupP A 2 2 = cupP A 0 0 * capP A 0 0
    rw [cupP_self, capP_succ_of_le A 1 0 (by omega), capP_succ_of_le A 0 0 le_rfl, capP_self, cupP_self,
      wr2_cupEnd]
  | succ n ih =>
    rcases Nat.lt_or_ge (i + k) (n + 1) with hlt | hge
    · rw [capP_succ_of_le A n i (by omega), cupP_succ_of_le A (n + 2) (i + 2 + k) (by omega),
        cupP_succ_of_le A n (i + k) (by omega), capP_succ_of_le A (n + 2) i (by omega), ← wrM_mul, ← wrM_mul,
        ih (by omega)]
    · have hk : i + 2 + k = n + 1 + 2 := by omega
      have hik : i + k = n + 1 := by omega
      rw [hk, hik, cupP_self, cupP_self, capP_succ_of_le A (n + 2) i (by omega),
        capP_succ_of_le A (n + 1) i (by omega), wr2_cupEnd]

end Tensor
end TLC
end JonesRec
