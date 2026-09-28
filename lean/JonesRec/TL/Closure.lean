import JonesRec.TL.Idempotents
import JonesRec.TL.Vertex

/-!
# Partial closure preserves the Temperley–Lieb algebra

The bubble move of layer 2 (`Bubble.lean`) rests on one structural fact: capping two strands of an element of
the Temperley–Lieb algebra on `N + 2` strands, and cupping them back, gives an element of the Temperley–Lieb
algebra on `N` strands — the span `JW.A (tl N) N` of the words in the cap–cups. This file proves it, positionally:

* **a cap past one letter** (`cap_e`): for the cap at position `i ≤ N` and the letter `e (N + 2) j`, the letter
  slides to the left of the cap unchanged when `j < i` (`cap_e_lt`, `cap_e_far_left`) or as `e N (j - 2)` when
  `j ≥ i + 3` (`cap_e_gt`, `cap_e_far_right`); it is absorbed as a zigzag when `j = i` (`cap_e_self`, the cap
  moves to `i - 1`) or `j = i + 2` (`cap_e_succ2`, the cap moves to `i + 1`); and it is a loop when `j = i + 1`
  (`cap_e_succ`, a factor `δ`);
* **a cap past a word** (`cap_word`): by induction, `cap N i ∘ word l = c • (word l' ∘ cap N i')` for a scalar
  `c` (a power of `δ`), a word `l'` in the letters of `N` strands and some position `i' ≤ N`;
* **a cap on a cup at any two positions is a word** (`cap_cup_mem`): the loop, the two zigzags, or — when the
  positions are far apart — a product of consecutive cap–cups `e (i + 1) ⋯ e (i + k + 1)` (`cup_cap_word`,
  `cap_cup_word`, from `cap_cup` / `cup_cap` and repeated zigzags);
* hence **`cap N i ∘ x ∘ cup N i ∈ A (tl N) N`** for every `x ∈ A (tl (N + 2)) (N + 2)` (`cap_A_cup_mem`, span
  induction), and, iterating over the nested cups and caps of the vertex, `capsN ∘ x ∘ cupsN ∈ A (tl (n + p)) (n + p)`
  (`capsN_A_cupsN_mem`).

The idempotents themselves lie in the algebra (`f_mem_A`, `fsh_mem_A`, `ff_mem_A`), so the bubble
`capsN ∘ (f_a ⊗ f_b) ∘ cupsN` does.
-/

namespace JonesRec

namespace JW

variable {K R : Type*} [Field K] [Ring R] [Algebra K R] (T : TL K R)

/-- The algebra of the first `m` strands lies in that of the first `n ≥ m`. -/
theorem A_mono {m n : ℕ} (h : m ≤ n) : A T m ≤ A T n :=
  Submodule.span_mono fun _ ⟨l, hl, hx⟩ => ⟨l, hl.mono h, hx⟩

/-- The span of the words is closed under products: it is an algebra. -/
theorem A_mul_A {n : ℕ} {x y : R} (hx : x ∈ A T n) (hy : y ∈ A T n) : x * y ∈ A T n := by
  have hxy : x * y ∈ Submodule.span K (allWords T n) * Submodule.span K (allWords T n) :=
    Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at hxy
  refine Submodule.span_mono ?_ hxy
  rintro _ ⟨a, ⟨l, hl, rfl⟩, b, ⟨l', hl', rfl⟩, rfl⟩
  exact ⟨l ++ l', hl.append hl', (word_append T l l').symm⟩

end JW

namespace TLC

universe u

namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### A cap past one letter -/

/-- The letter is to the left of the cap: it slides past unchanged. -/
theorem cap_e_lt (N i j : ℕ) (hj : 1 ≤ j) (hji : j < i) (hi : i ≤ N) :
    T.comp (T.cap N i) (T.e (N + 2) j) = T.comp (T.e N j) (T.cap N i) := by
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = a + 2 + k := ⟨i - (a + 2), by omega⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
  exact T.cap_e_far_left N' a k (by omega)

/-- The letter is on the strand before the cap and the cap's first strand: a zigzag, the cap moves down. -/
theorem cap_e_self (N i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ N) :
    T.comp (T.cap N i) (T.e (N + 2) i) = T.cap N (i - 1) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [T.e_eq (N' + 1) i' (by omega), ← T.comp_assoc, T.zag N' i' (by omega), T.id_comp]
  rfl

/-- The letter is on the cap's own two strands: a loop. -/
theorem cap_e_succ (N i : ℕ) (hi : i ≤ N) :
    T.comp (T.cap N i) (T.e (N + 2) (i + 1)) = T.δ • T.cap N i := by
  rw [T.e_eq N i hi, ← T.comp_assoc, T.loop N i hi, T.comp_smul_left, T.id_comp]

/-- The letter is on the cap's second strand and the one after: a zigzag, the cap moves up. -/
theorem cap_e_succ2 (N i : ℕ) (hi : i + 1 ≤ N) :
    T.comp (T.cap N i) (T.e (N + 2) (i + 2)) = T.cap N (i + 1) := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [T.e_eq (N' + 1) (i + 1) (by omega), ← T.comp_assoc, T.zig N' i (by omega), T.id_comp]

/-- The letter is to the right of the cap: it slides past, down by two strands. -/
theorem cap_e_gt (N i j : ℕ) (hij : i + 3 ≤ j) (hj : j ≤ N + 1) :
    T.comp (T.cap N i) (T.e (N + 2) j) = T.comp (T.e N (j - 2)) (T.cap N i) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + 3 + k := ⟨j - (i + 3), by omega⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
  rw [show i + 3 + k - 2 = i + 1 + k by omega]
  exact T.cap_e_far_right N' i k (by omega)

/-- **A cap past one letter**: `cap N i ∘ e (N + 2) j = c • (word l' ∘ cap N i')` with `l'` empty or a single
letter of `N` strands. -/
theorem cap_e (N i j : ℕ) (hi : i ≤ N) (hj1 : 1 ≤ j) (hj2 : j ≤ N + 1) :
    ∃ (c : K) (l' : List ℕ) (i' : ℕ), JW.InRange N l' ∧ i' ≤ N ∧
      T.comp (T.cap N i) (T.e (N + 2) j) = c • T.comp (JW.word (T.tl N) l') (T.cap N i') := by
  obtain h | h | h | h | h : j < i ∨ j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i + 3 ≤ j := by omega
  · refine ⟨1, [j], i, fun x hx => ?_, hi, ?_⟩
    · rw [List.mem_singleton] at hx; subst hx; exact ⟨hj1, by omega⟩
    · rw [T.cap_e_lt N i j hj1 h hi, one_smul, JW.word_cons, JW.word_nil, tl_e, mul_one]
  · subst h
    refine ⟨1, [], j - 1, fun x hx => absurd hx List.not_mem_nil, by omega, ?_⟩
    rw [T.cap_e_self N j hj1 hi, one_smul, JW.word_nil, T.one_def, T.id_comp]
  · subst h
    refine ⟨T.δ, [], i, fun x hx => absurd hx List.not_mem_nil, hi, ?_⟩
    rw [T.cap_e_succ N i hi, JW.word_nil, T.one_def, T.id_comp]
  · subst h
    refine ⟨1, [], i + 1, fun x hx => absurd hx List.not_mem_nil, by omega, ?_⟩
    rw [T.cap_e_succ2 N i (by omega), one_smul, JW.word_nil, T.one_def, T.id_comp]
  · refine ⟨1, [j - 2], i, fun x hx => ?_, hi, ?_⟩
    · rw [List.mem_singleton] at hx; subst hx; exact ⟨by omega, by omega⟩
    · rw [T.cap_e_gt N i j h hj2, one_smul, JW.word_cons, JW.word_nil, tl_e, mul_one]

/-! ### A cap past a word -/

/-- **A cap past a word**: `cap N i ∘ word l = c • (word l' ∘ cap N i')` for a scalar `c`, a word `l'` in the
letters of `N` strands and a position `i' ≤ N`. -/
theorem cap_word (N : ℕ) (l : List ℕ) (hl : JW.InRange (N + 2) l) :
    ∀ i, i ≤ N → ∃ (c : K) (l' : List ℕ) (i' : ℕ), JW.InRange N l' ∧ i' ≤ N ∧
      T.comp (T.cap N i) (JW.word (T.tl (N + 2)) l) = c • T.comp (JW.word (T.tl N) l') (T.cap N i') := by
  induction l with
  | nil =>
    intro i hi
    refine ⟨1, [], i, fun x hx => absurd hx List.not_mem_nil, hi, ?_⟩
    rw [JW.word_nil, JW.word_nil, one_smul, T.one_def, T.one_def, T.comp_id, T.id_comp]
  | cons j l ih =>
    intro i hi
    have hj := hl j List.mem_cons_self
    obtain ⟨c₁, l₁, i₁, hl₁, hi₁, h₁⟩ := T.cap_e N i j hi hj.1 (by omega)
    obtain ⟨c₂, l₂, i₂, hl₂, hi₂, h₂⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem j hx)) i₁ hi₁
    refine ⟨c₁ * c₂, l₁ ++ l₂, i₂, hl₁.append hl₂, hi₂, ?_⟩
    rw [JW.word_cons, tl_e, T.mul_def, ← T.comp_assoc, h₁, T.comp_smul_left, T.comp_assoc, h₂,
      T.comp_smul_right, smul_smul, ← T.comp_assoc, ← T.mul_def, ← JW.word_append]

/-! ### A cap on a cup at any two positions -/

/-- `cup n i ∘ cap n (i + k)` is the word `e (i + 1) e (i + 2) ⋯ e (i + k + 1)` of `n + 2` strands: repeated
zigzags. -/
theorem cup_cap_word (n i : ℕ) : ∀ k, i + k ≤ n →
    ∃ l : List ℕ, JW.InRange (n + 2) l ∧ T.comp (T.cup n i) (T.cap n (i + k)) = JW.word (T.tl (n + 2)) l
  | 0, h => ⟨[i + 1], fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ⟨by omega, by omega⟩, by
      show T.comp (T.cup n i) (T.cap n i) = _
      rw [JW.word_cons, JW.word_nil, mul_one, tl_e, T.e_eq n i h]⟩
  | k + 1, h => by
    obtain ⟨l, hl, hw⟩ := cup_cap_word n i k (by omega)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    refine ⟨l ++ [i + k + 2], hl.append fun x hx => ?_, ?_⟩
    · rw [List.mem_singleton] at hx; subst hx; exact ⟨by omega, by omega⟩
    · show T.comp (T.cup (n' + 1) i) (T.cap (n' + 1) (i + k + 1)) = _
      rw [JW.word_append, ← hw, JW.word_cons, JW.word_nil, mul_one, tl_e, T.e_eq (n' + 1) (i + k + 1) (by omega),
        T.mul_def, T.comp_assoc, ← T.comp_assoc (T.cap (n' + 1) (i + k)), T.zig n' (i + k) (by omega), T.id_comp]

/-- `cup n (i + k) ∘ cap n i` is the word `e (i + k + 1) ⋯ e (i + 2) e (i + 1)` of `n + 2` strands. -/
theorem cap_cup_word (n i : ℕ) : ∀ k, i + k ≤ n →
    ∃ l : List ℕ, JW.InRange (n + 2) l ∧ T.comp (T.cup n (i + k)) (T.cap n i) = JW.word (T.tl (n + 2)) l
  | 0, h => ⟨[i + 1], fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ⟨by omega, by omega⟩, by
      show T.comp (T.cup n i) (T.cap n i) = _
      rw [JW.word_cons, JW.word_nil, mul_one, tl_e, T.e_eq n i h]⟩
  | k + 1, h => by
    obtain ⟨l, hl, hw⟩ := cap_cup_word n i k (by omega)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    refine ⟨(i + k + 2) :: l, fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨by omega, by omega⟩
      · exact hl x hx
    · show T.comp (T.cup (n' + 1) (i + k + 1)) (T.cap (n' + 1) i) = _
      rw [JW.word_cons, ← hw, tl_e, T.e_eq (n' + 1) (i + k + 1) (by omega), T.mul_def, T.comp_assoc,
        ← T.comp_assoc (T.cap (n' + 1) (i + k + 1)), T.zag n' (i + k) (by omega), T.id_comp]

/-- **A cap on a cup at any two positions is in the algebra**: the loop (`i' = i`), a zigzag (`|i' - i| = 1`),
or a word of consecutive cap–cups (far apart). -/
theorem cap_cup_mem (N i i' : ℕ) (hi : i ≤ N) (hi' : i' ≤ N) :
    (T.comp (T.cap N i') (T.cup N i) : T.End N) ∈ JW.A (T.tl N) N := by
  obtain h | h | h | h | h : i' = i ∨ i' = i + 1 ∨ i = i' + 1 ∨ i + 2 ≤ i' ∨ i' + 2 ≤ i := by omega
  · subst h
    rw [T.loop N i' hi']
    exact Submodule.smul_mem _ _ (JW.one_mem_A (T.tl N) N)
  · subst h
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [T.zag N' i (by omega)]
    exact JW.one_mem_A (T.tl (N' + 1)) (N' + 1)
  · subst h
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [T.zig N' i' (by omega)]
    exact JW.one_mem_A (T.tl (N' + 1)) (N' + 1)
  · obtain ⟨k, rfl⟩ : ∃ k, i' = i + 2 + k := ⟨i' - (i + 2), by omega⟩
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
    rw [T.cap_cup N' i k (by omega)]
    obtain ⟨l, hl, hw⟩ := T.cup_cap_word N' i k (by omega)
    rw [hw]
    exact Submodule.subset_span ⟨l, hl, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, i = i' + 2 + k := ⟨i - (i' + 2), by omega⟩
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
    rw [T.cup_cap N' i' k (by omega)]
    obtain ⟨l, hl, hw⟩ := T.cap_cup_word N' i' k (by omega)
    rw [hw]
    exact Submodule.subset_span ⟨l, hl, rfl⟩

/-! ### Partial closure preserves the algebra -/

/-- **Partial closure preserves the Temperley–Lieb algebra**: `cap N i ∘ x ∘ cup N i ∈ A (tl N) N` for every
`x ∈ A (tl (N + 2)) (N + 2)`. -/
theorem cap_A_cup_mem (N i : ℕ) (hi : i ≤ N) {x : T.End (N + 2)} (hx : x ∈ JW.A (T.tl (N + 2)) (N + 2)) :
    T.comp (T.cap N i) (T.comp x (T.cup N i)) ∈ JW.A (T.tl N) N := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨c, l', i', hl', hi', h⟩ := T.cap_word N l hl i hi
    rw [← T.comp_assoc, h, T.comp_smul_left, T.comp_assoc, ← T.mul_def]
    exact Submodule.smul_mem _ c
      (JW.A_mul_A _ (Submodule.subset_span ⟨l', hl', rfl⟩) (T.cap_cup_mem N i i' hi hi'))
  | zero => rw [T.zero_comp, T.comp_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [T.comp_add_left, T.comp_add_right]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [T.comp_smul_left, T.comp_smul_right]; exact Submodule.smul_mem _ c hx

/-- **Iterated**: the nested caps and cups of the vertex take `A (tl (n + p + 2 m)) (n + p + 2 m)` into
`A (tl (n + p)) (n + p)`. -/
theorem capsN_A_cupsN_mem (n p : ℕ) : ∀ (m : ℕ) (x : T.End (n + p + 2 * m)),
    x ∈ JW.A (T.tl (n + p + 2 * m)) (n + p + 2 * m) →
      T.comp (T.capsN n p m) (T.comp x (T.cupsN n p m)) ∈ JW.A (T.tl (n + p)) (n + p)
  | 0, x, hx => by
    show T.comp (T.id (n + p)) (T.comp x (T.id (n + p))) ∈ JW.A (T.tl (n + p)) (n + p)
    rw [T.id_comp, T.comp_id]
    exact hx
  | m + 1, x, hx => by
    rw [T.capsN_succ, T.cupsN_succ, T.comp_assoc, ← T.comp_assoc x, ← T.comp_assoc (T.cap _ _)]
    exact capsN_A_cupsN_mem n p m _ (T.cap_A_cup_mem (n + p + 2 * m) (p + m) (by omega) hx)

/-! ### The idempotents lie in the algebra -/

/-- `f N a ∈ A (tl N) N`. -/
theorem f_mem_A (N a : ℕ) (ha : a ≤ N) : T.f N a ∈ JW.A (T.tl N) N :=
  JW.A_mono (T.tl N) ha (JW.f_mem_A (T.tl N) a)

/-- `fsh N k b ∈ A (tl N) N`. -/
theorem fsh_mem_A (N k b : ℕ) (h : k + b ≤ N) : T.fsh N k b ∈ JW.A (T.tl N) N := by
  have := Submodule.add_mem _ (JW.I_le_A (T.tl N) N (T.fsh_sub_one_mem N k b N h)) (JW.one_mem_A (T.tl N) N)
  simpa using this

/-- `f_a ⊗ f_b ∈ A (tl N) N`. -/
theorem ff_mem_A (N a b : ℕ) (hab : a + b ≤ N) : T.ff N a b ∈ JW.A (T.tl N) N :=
  JW.A_mul_A (T.tl N) (T.f_mem_A N a (by omega)) (T.fsh_mem_A N a b hab)

end TLCat
end TLC
end JonesRec

-- No `sorry`: each prints only Lean's three standard axioms (or fewer).
#print axioms JonesRec.TLC.TLCat.cap_word
#print axioms JonesRec.TLC.TLCat.cap_A_cup_mem
#print axioms JonesRec.TLC.TLCat.capsN_A_cupsN_mem
#print axioms JonesRec.TLC.TLCat.ff_mem_A
