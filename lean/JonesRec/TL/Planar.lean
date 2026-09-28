import JonesRec.TL.Cat

/-!
# The Temperley–Lieb category: derived planar lemmas

Positional consequences of the interface of `Cat.lean`, with no Jones–Wenzl content. They are the diagram facts
the theta-net computation of layer 3(a) uses:

* bilinearity helpers for `comp` (`comp_zero`, `zero_comp`, `comp_sub_left`, `comp_sub_right`) and the swap of
  two commuting endomorphisms inside a composite (`comp_swap`);
* the cap–cup `e n i` vanishes outside `1 ≤ i < n` (`e_zero`, `e_of_ge`);
* far commutation of a cap or cup with a cap–cup on its left (`cap_e_far_left`, `cup_e_far_left`) or on its right
  (`cap_e_far_right`, `cup_e_far_right`, where the cap–cup moves down by two strands);
* a cap or cup absorbs the cap–cup on its own two strands up to `δ` (`cap_eq_smul_cap_e`, `cup_eq_smul_e_cup`);
* the four planar facts of the key computation: with `cap₀ = cap N a`, `cup₀ = cup N a` on strands `a + 1, a + 2`
  of `N + 2`, `e_a` joining strand `a` to the first strand of the cup and `e_{a+2}` joining its second strand to
  strand `a + 3`, one has `cap₀ cup₀ = δ` (`planar_loop`), `cap₀ e_a cup₀ = 1` (`planar_e_left`),
  `cap₀ e_{a+2} cup₀ = 1` (`planar_e_right`) and `cap₀ e_a e_{a+2} cup₀ = e N a` (`planar_e_both`, the cap–cup
  joining strands `a, a + 1` of `N`). Since `e _ 0 = 0`, the facts involving `e_a` are stated with `a = a' + 1`.
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### Bilinearity helpers -/

theorem comp_zero {n m k : ℕ} (x : T.Hom m k) : T.comp x (0 : T.Hom n m) = 0 := by
  simpa using T.comp_smul_right (0 : K) x (0 : T.Hom n m)

theorem zero_comp {n m k : ℕ} (z : T.Hom n m) : T.comp (0 : T.Hom m k) z = 0 := by
  simpa using T.comp_smul_left (0 : K) (0 : T.Hom m k) z

theorem comp_sub_left {n m k : ℕ} (x y : T.Hom m k) (z : T.Hom n m) :
    T.comp (x - y) z = T.comp x z - T.comp y z := by
  rw [sub_eq_add_neg, T.comp_add_left, ← neg_one_smul K y, T.comp_smul_left, neg_one_smul, ← sub_eq_add_neg]

theorem comp_sub_right {n m k : ℕ} (x : T.Hom m k) (y z : T.Hom n m) :
    T.comp x (y - z) = T.comp x y - T.comp x z := by
  rw [sub_eq_add_neg, T.comp_add_right, ← neg_one_smul K z, T.comp_smul_right, neg_one_smul, ← sub_eq_add_neg]

/-- Swapping two commuting endomorphisms inside a composite. -/
theorem comp_swap {n k : ℕ} (x y : T.End n) (h : x * y = y * x) (Y : T.Hom k n) :
    T.comp x (T.comp y Y) = T.comp y (T.comp x Y) := by
  rw [← T.comp_assoc, ← T.mul_def, h, T.mul_def, T.comp_assoc]

/-! ### The cap–cup outside its range -/

theorem e_zero (n : ℕ) : T.e n 0 = 0 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => simp [e]

theorem e_of_ge (n i : ℕ) (h : n ≤ i) : T.e n i = 0 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => simp only [e, if_neg (show ¬(1 ≤ i ∧ i ≤ n + 1) by omega)]

/-! ### Far commutation of a cap or cup with a cap–cup -/

/-- A cap at `a + 2 + k` past the cap–cup `e (a + 1)` on its left. -/
theorem cap_e_far_left (N a k : ℕ) (h : a + k ≤ N) :
    T.comp (T.cap (N + 2) (a + 2 + k)) (T.e (N + 4) (a + 1)) =
      T.comp (T.e (N + 2) (a + 1)) (T.cap (N + 2) (a + 2 + k)) := by
  show T.comp (T.cap (N + 2) (a + 2 + k)) (T.e (N + 2 + 2) (a + 1)) =
    T.comp (T.e (N + 2) (a + 1)) (T.cap (N + 2) (a + 2 + k))
  rw [T.e_eq (N + 2) a (by omega), T.e_eq N a (by omega),
    ← T.comp_assoc (T.cap (N + 2) (a + 2 + k)), T.cap_cup N a k h, T.comp_assoc, ← T.cap_cap N a k h,
    ← T.comp_assoc]

/-- A cup at `a + 2 + k` past the cap–cup `e (a + 1)` on its left. -/
theorem cup_e_far_left (N a k : ℕ) (h : a + k ≤ N) :
    T.comp (T.e (N + 4) (a + 1)) (T.cup (N + 2) (a + 2 + k)) =
      T.comp (T.cup (N + 2) (a + 2 + k)) (T.e (N + 2) (a + 1)) := by
  show T.comp (T.e (N + 2 + 2) (a + 1)) (T.cup (N + 2) (a + 2 + k)) =
    T.comp (T.cup (N + 2) (a + 2 + k)) (T.e (N + 2) (a + 1))
  rw [T.e_eq (N + 2) a (by omega), T.e_eq N a (by omega),
    T.comp_assoc, T.cup_cap N a k h, ← T.comp_assoc, ← T.cup_cup N a k h, T.comp_assoc]

/-- A cap at `i` past the cap–cup `e (i + 3 + k)` on its right: it becomes `e (i + 1 + k)`. -/
theorem cap_e_far_right (N i k : ℕ) (h : i + k ≤ N) :
    T.comp (T.cap (N + 2) i) (T.e (N + 4) (i + 3 + k)) =
      T.comp (T.e (N + 2) (i + 1 + k)) (T.cap (N + 2) i) := by
  show T.comp (T.cap (N + 2) i) (T.e (N + 2 + 2) (i + 3 + k)) =
    T.comp (T.e (N + 2) (i + 1 + k)) (T.cap (N + 2) i)
  rw [show i + 3 + k = i + 2 + k + 1 by omega, show i + 1 + k = i + k + 1 by omega,
    T.e_eq (N + 2) (i + 2 + k) (by omega), T.e_eq N (i + k) (by omega),
    ← T.comp_assoc, T.cup_cap N i k h, T.comp_assoc, T.cap_cap N i k h, ← T.comp_assoc]

/-- A cup at `i` past the cap–cup `e (i + 3 + k)` on its right. -/
theorem cup_e_far_right (N i k : ℕ) (h : i + k ≤ N) :
    T.comp (T.e (N + 4) (i + 3 + k)) (T.cup (N + 2) i) =
      T.comp (T.cup (N + 2) i) (T.e (N + 2) (i + 1 + k)) := by
  show T.comp (T.e (N + 2 + 2) (i + 3 + k)) (T.cup (N + 2) i) =
    T.comp (T.cup (N + 2) i) (T.e (N + 2) (i + 1 + k))
  rw [show i + 3 + k = i + 2 + k + 1 by omega, show i + 1 + k = i + k + 1 by omega,
    T.e_eq (N + 2) (i + 2 + k) (by omega), T.e_eq N (i + k) (by omega),
    T.comp_assoc, T.cap_cup N i k h, ← T.comp_assoc, T.cup_cup N i k h, T.comp_assoc]

/-! ### A cap or cup absorbs the cap–cup on its own strands -/

theorem cap_eq_smul_cap_e (N i : ℕ) (hi : i ≤ N) (hδ : T.δ ≠ 0) :
    T.cap N i = T.δ⁻¹ • T.comp (T.cap N i) (T.e (N + 2) (i + 1)) := by
  rw [T.e_eq N i hi, ← T.comp_assoc, T.loop N i hi, T.comp_smul_left, T.id_comp, smul_smul,
    inv_mul_cancel₀ hδ, one_smul]

theorem cup_eq_smul_e_cup (N i : ℕ) (hi : i ≤ N) (hδ : T.δ ≠ 0) :
    T.cup N i = T.δ⁻¹ • T.comp (T.e (N + 2) (i + 1)) (T.cup N i) := by
  rw [T.e_eq N i hi, T.comp_assoc, T.loop N i hi, T.comp_smul_right, T.comp_id, smul_smul,
    inv_mul_cancel₀ hδ, one_smul]

/-! ### The four planar facts

`cap₀ = cap N a`, `cup₀ = cup N a` (strands `a + 1, a + 2` of `N + 2`); `e_a = e (N + 2) a` joins strand `a` (the
last of the `a`-block) to the first strand of the cup; `e_{a+2} = e (N + 2) (a + 2)` joins the second strand of
the cup to the first of the `b`-block. `e_a` needs `a ≥ 1` (`e _ 0 = 0`), so `a = a' + 1` there. -/

/-- `cap₀ ∘ cup₀ = δ`. -/
theorem planar_loop (N a : ℕ) (ha : a ≤ N) : T.comp (T.cap N a) (T.cup N a) = T.δ • T.id N := T.loop N a ha

/-- `cap₀ ∘ e_a ∘ cup₀ = 1`. -/
theorem planar_e_left (N a : ℕ) (ha : a ≤ N) :
    T.comp (T.cap (N + 1) (a + 1)) (T.comp (T.e (N + 3) (a + 1)) (T.cup (N + 1) (a + 1))) = T.id (N + 1) := by
  show T.comp (T.cap (N + 1) (a + 1)) (T.comp (T.e (N + 1 + 2) (a + 1)) (T.cup (N + 1) (a + 1))) = T.id (N + 1)
  rw [T.e_eq (N + 1) a (by omega), T.comp_assoc, ← T.comp_assoc (T.cap (N + 1) (a + 1)), T.zag N a ha,
    T.id_comp, T.zig N a ha]

/-- `cap₀ ∘ e_{a+2} ∘ cup₀ = 1`. -/
theorem planar_e_right (N a : ℕ) (ha : a ≤ N) :
    T.comp (T.cap (N + 1) a) (T.comp (T.e (N + 3) (a + 2)) (T.cup (N + 1) a)) = T.id (N + 1) := by
  show T.comp (T.cap (N + 1) a) (T.comp (T.e (N + 1 + 2) (a + 1 + 1)) (T.cup (N + 1) a)) = T.id (N + 1)
  rw [T.e_eq (N + 1) (a + 1) (by omega), T.comp_assoc, ← T.comp_assoc (T.cap (N + 1) a), T.zig N a ha,
    T.id_comp, T.zag N a ha]

/-- `cap₀ ∘ e_a ∘ e_{a+2} ∘ cup₀ = e_a'`, the cap–cup joining the last strand of the `a`-block to the first of the
`b`-block on `N` strands. -/
theorem planar_e_both (N a : ℕ) (ha : a ≤ N) :
    T.comp (T.cap (N + 2) (a + 1))
      (T.comp (T.e (N + 4) (a + 1)) (T.comp (T.e (N + 4) (a + 3)) (T.cup (N + 2) (a + 1)))) =
      T.e (N + 2) (a + 1) := by
  show T.comp (T.cap (N + 2) (a + 1))
      (T.comp (T.e (N + 2 + 2) (a + 1)) (T.comp (T.e (N + 2 + 2) (a + 2 + 1)) (T.cup (N + 2) (a + 1)))) =
      T.e (N + 2) (a + 1)
  have h := T.cup_cap N a 0 (by omega)
  simp only [Nat.add_zero] at h
  rw [T.e_eq (N + 2) a (by omega), T.e_eq (N + 2) (a + 2) (by omega), T.e_eq N a ha]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.cap (N + 2) (a + 1)), T.zag (N + 1) a (by omega), T.id_comp,
    T.zag (N + 1) (a + 1) (by omega), T.comp_id, h]

end TLCat
end TLC
end JonesRec

-- No `sorry`: each prints only Lean's three standard axioms (or fewer).
#print axioms JonesRec.TLC.TLCat.cap_e_far_right
#print axioms JonesRec.TLC.TLCat.cap_eq_smul_cap_e
#print axioms JonesRec.TLC.TLCat.planar_e_both
