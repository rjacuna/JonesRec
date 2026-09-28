import JonesRec.JonesWenzl

/-!
# Jones–Wenzl infrastructure for the theta net, at the JW level

The theta net of layer 3 lands the Jones–Wenzl idempotents of `JonesWenzl.lean` on blocks of strands of a
`TLCat` and moves caps and cups past them. Everything that needs no category — only a `JW.TL` structure on a
`K`-algebra — is collected here.

* `f_rel`: the Wenzl recursion is natural. Any relation between two algebras compatible with `1`, products and
  `x - c • y` and holding between the generators holds between the idempotents. One lemma replaces the strong
  inductions for caps and cups past `f`, caps past a shifted `fsh`, and `f` commuting with a far `fsh`.
* `word_map`, `I_le_of_map`, `f_sub_one_mem_of_map`: words of one structure are words of another when the
  generators are renamed, so the ideal of one lies in the ideal of the other (this is the ideal-inclusion lemma
  behind the absorption `F ∘ cup ∘ F' = F ∘ cup`).
* `TL.shift`: the block of strands after strand `k` (`Cat.lean`'s `tlShift`, at the JW level).
* `TL.refl`: the reflected structure `e i ↦ e (w - i)` on the first `w` strands (`up`/`down` swap, `far` is
  symmetric). `JW.key`/`JW.main` applied to it give the first-strand Wenzl recursion for free; no mirror of `key`
  is needed.
* `f_refl_eq_shift`: the idempotent built by the reflected recursion on `m + j` strands is the standard one on the
  block after strand `j`, by `unique`.
-/

namespace JonesRec
namespace JW

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

/-! ### Naturality of the Wenzl recursion -/

/-- If a relation between two algebras is compatible with `1`, products and `x - c • y`, and holds between the
generators `e j`, `1 ≤ j < n`, then it holds between the idempotents `f n`. -/
theorem f_rel {R₁ R₂ : Type*} [Ring R₁] [Algebra K R₁] [Ring R₂] [Algebra K R₂]
    (T₁ : TL K R₁) (T₂ : TL K R₂) (hδ : T₁.δ = T₂.δ) (P : R₁ → R₂ → Prop)
    (h1 : P 1 1) (hmul : ∀ x x' y y', P x x' → P y y' → P (x * y) (x' * y'))
    (hsub : ∀ (c : K) x x' y y', P x x' → P y y' → P (x - c • y) (x' - c • y'))
    (n : ℕ) (he : ∀ j, 1 ≤ j → j < n → P (T₁.e j) (T₂.e j)) : P (f T₁ n) (f T₂ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih, he with
    | 0, _, _ => simpa using h1
    | 1, _, _ => simpa using h1
    | m + 2, ih, he =>
      have hg := ih (m + 1) (by omega) (fun j h1 h2 => he j h1 (by omega))
      rw [f_add_two, f_add_two, hδ]
      exact hsub _ _ _ _ _ hg (hmul _ _ _ _ (hmul _ _ _ _ hg (he (m + 1) (by omega) (by omega))) hg)

/-- Special case: two structures on the same algebra with the same generators in range have the same `f`. -/
theorem f_congr (T₁ T₂ : TL K R) (hδ : T₁.δ = T₂.δ) (n : ℕ) (he : ∀ j, 1 ≤ j → j < n → T₁.e j = T₂.e j) :
    f T₁ n = f T₂ n :=
  f_rel T₁ T₂ hδ (fun x y => x = y) rfl (fun _ _ _ _ hx hy => by rw [hx, hy])
    (fun _ _ _ _ _ hx hy => by rw [hx, hy]) n he

/-! ### Renaming the generators of a word -/

/-- A word in the generators of `T₁` is the word in the renamed generators of `T₂`. -/
theorem word_map (T₁ T₂ : TL K R) (σ : ℕ → ℕ) (l : List ℕ) (he : ∀ i ∈ l, T₁.e i = T₂.e (σ i)) :
    word T₁ l = word T₂ (l.map σ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, word_cons, word_cons, he i List.mem_cons_self,
      ih (fun j hj => he j (List.mem_cons_of_mem i hj))]

/-- The ideal of `T₁` on `n₁` strands lies in the ideal of `T₂` on `n₂` strands when the generators of `T₁` in range
are generators of `T₂` in range. -/
theorem I_le_of_map (T₁ T₂ : TL K R) (σ : ℕ → ℕ) (n₁ n₂ : ℕ)
    (hσ : ∀ i, 1 ≤ i → i < n₁ → 1 ≤ σ i ∧ σ i < n₂) (he : ∀ i, 1 ≤ i → i < n₁ → T₁.e i = T₂.e (σ i)) :
    I T₁ n₁ ≤ I T₂ n₂ := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨l, hne, hl, rfl⟩
  refine Submodule.subset_span ⟨l.map σ, by simpa using hne, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    exact hσ i (hl i hi).1 (hl i hi).2
  · exact word_map T₁ T₂ σ l fun i hi => he i (hl i hi).1 (hl i hi).2

/-- `f n - 1` lies in the ideal of any structure whose generators contain the renamed ones. -/
theorem f_sub_one_mem_of_map (T₁ T₂ : TL K R) (σ : ℕ → ℕ) (n₁ n₂ : ℕ)
    (hσ : ∀ i, 1 ≤ i → i < n₁ → 1 ≤ σ i ∧ σ i < n₂) (he : ∀ i, 1 ≤ i → i < n₁ → T₁.e i = T₂.e (σ i)) :
    f T₁ n₁ - 1 ∈ I T₂ n₂ :=
  I_le_of_map T₁ T₂ σ n₁ n₂ hσ he (f_sub_one_mem T₁ n₁)

/-! ### The shifted and the reflected structures -/

/-- The block of strands after strand `k` (`Cat.lean`'s `tlShift`, at the JW level). -/
def TL.shift (T : TL K R) (k : ℕ) : TL K R where
  N := T.N - k
  δ := T.δ
  e i := T.e (k + i)
  sq i h1 h2 := T.sq (k + i) (by omega) (by omega)
  up i h1 h2 := T.up (k + i) (by omega) (by omega)
  down i h1 h2 := T.down (k + i) (by omega) (by omega)
  far i j h1 h2 h3 := T.far (k + i) (k + j) (by omega) (by omega) (by omega)

@[simp] theorem TL.shift_e (T : TL K R) (k i : ℕ) : (T.shift k).e i = T.e (k + i) := rfl
@[simp] theorem TL.shift_δ (T : TL K R) (k : ℕ) : (T.shift k).δ = T.δ := rfl
@[simp] theorem TL.shift_N (T : TL K R) (k : ℕ) : (T.shift k).N = T.N - k := rfl

/-- **The reflected structure** on the first `w` strands: `e i ↦ e (w - i)`, the cap–cup on strands `w - i, w - i + 1`.
Its `f n` is the Jones–Wenzl idempotent on the LAST `n` of the `w` strands, built by adding strands on the left.
(`N` is `w` when the reflection makes sense and `0` otherwise, so that no hypothesis is carried.) -/
def TL.refl (T : TL K R) (w : ℕ) : TL K R where
  N := if w ≤ T.N then w else 0
  δ := T.δ
  e i := T.e (w - i)
  sq i h1 h2 := by
    split_ifs at h2 with hw
    · exact T.sq (w - i) (by omega) (by omega)
    · omega
  up i h1 h2 := by
    split_ifs at h2 with hw
    · have h : w - i = w - (i + 1) + 1 := by omega
      rw [h]; exact T.down (w - (i + 1)) (by omega) (by omega)
    · omega
  down i h1 h2 := by
    split_ifs at h2 with hw
    · have h : w - i = w - (i + 1) + 1 := by omega
      rw [h]; exact T.up (w - (i + 1)) (by omega) (by omega)
    · omega
  far i j h1 h2 h3 := by
    split_ifs at h3 with hw
    · exact (T.far (w - j) (w - i) (by omega) (by omega) (by omega)).symm
    · omega

@[simp] theorem TL.refl_e (T : TL K R) (w i : ℕ) : (T.refl w).e i = T.e (w - i) := rfl
@[simp] theorem TL.refl_δ (T : TL K R) (w : ℕ) : (T.refl w).δ = T.δ := rfl
theorem TL.refl_N (T : TL K R) (w : ℕ) : (T.refl w).N = if w ≤ T.N then w else 0 := rfl
theorem TL.refl_N_of_le (T : TL K R) {w : ℕ} (hw : w ≤ T.N) : (T.refl w).N = w := by
  rw [TL.refl_N, if_pos hw]

/-- `Good` only depends on `δ`. -/
theorem Good.refl {T : TL K R} {w n : ℕ} (h : Good T n) : Good (T.refl w) n := h
/-- `Good` only depends on `δ`. -/
theorem Good.shift {T : TL K R} {k n : ℕ} (h : Good T n) : Good (T.shift k) n := h

/-- **The reflected recursion builds the same idempotent**: on `m + j` strands, `f (refl (m + j)) m` is the standard
`f m` of the block after strand `j`.  By `unique`: it is `1 + (ideal of the block)` (its words are words in the block's
generators, reversed), and it is killed from the right by the block's generators (`f_mul_e` for the reflected
structure, whose generators these are). -/
theorem f_refl_eq_shift (T : TL K R) (m j : ℕ) (hN : m + j ≤ T.N) (hΔ : Good T m) :
    f (T.refl (m + j)) m = f (T.shift j) m := by
  have hNr : m ≤ (T.refl (m + j)).N := by rw [T.refl_N_of_le hN]; omega
  refine unique (T.shift j) (n := m) (by show m ≤ T.N - j; omega) hΔ.shift ?_ ?_
  · refine f_sub_one_mem_of_map (T.refl (m + j)) (T.shift j) (fun i => m - i) m m
      (fun i h1 h2 => ⟨by omega, by omega⟩) (fun i h1 h2 => ?_)
    show T.e (m + j - i) = T.e (j + (m - i))
    congr 1; omega
  · intro i h1 h2
    have h := f_mul_e (T.refl (m + j)) m hNr hΔ.refl (i := m - i) (by omega) (by omega)
    rw [TL.refl_e, show m + j - (m - i) = j + i by omega] at h
    exact h

end JW
end JonesRec

#print axioms JonesRec.JW.f_rel
#print axioms JonesRec.JW.I_le_of_map
#print axioms JonesRec.JW.f_refl_eq_shift
