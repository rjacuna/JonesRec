import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import JonesRec.Engine.Algorithm

/-!
# Jones–Wenzl idempotents

The recoupling theory the engine rests on (`SixJ.lean`, `KauffmanLins.lean`) is built from the Jones–Wenzl
idempotents: the trivalent vertices are made of them, and the local moves those files assume are consequences of
three properties of theirs — each `f n` is an idempotent, it is killed by every cup and cap on its strands, and its
closure is the loop value `Δ n`.  This file proves those properties, from the Temperley–Lieb relations alone, by the
classical argument: Wenzl's recursion

    f (n + 1) = f n - (Δ (n - 1) / Δ n) • f n * e n * f n

and an induction whose one real step is the identity `e n * f n * e n = (Δ n / Δ (n - 1)) • f (n - 1) * e n`.

Everything is stated for an arbitrary algebra `R` over a field `K` in which elements `e 1, …, e (N - 1)` satisfy the
Temperley–Lieb relations with loop value `δ` (`TL`), so the results hold in every model at once: the Temperley–Lieb
algebra itself, the Kauffman bracket skein algebra of the disk, or any representation.  The only hypotheses are the
ones the recursion needs: the loop values it divides by are nonzero (`Good`).
-/

namespace JonesRec
namespace JW

open Finset

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

/-- The Temperley–Lieb relations on `N` strands with loop value `δ`: `e i`, for `1 ≤ i < N`, is the cap–cup on
strands `i` and `i + 1`. -/
structure TL (K R : Type*) [Field K] [Ring R] [Algebra K R] where
  /-- The number of strands. -/
  N : ℕ
  /-- The value of a closed loop. -/
  δ : K
  /-- `e i`, the cap–cup joining strands `i` and `i + 1`; only `1 ≤ i < N` is used. -/
  e : ℕ → R
  sq : ∀ i, 1 ≤ i → i < N → e i * e i = δ • e i
  up : ∀ i, 1 ≤ i → i + 1 < N → e i * e (i + 1) * e i = e i
  down : ∀ i, 1 ≤ i → i + 1 < N → e (i + 1) * e i * e (i + 1) = e (i + 1)
  far : ∀ i j, 1 ≤ i → i + 2 ≤ j → j < N → e i * e j = e j * e i

/-- The loop values, the Chebyshev recursion `Δ 0 = 1`, `Δ 1 = δ`, `Δ (n + 2) = δ Δ (n + 1) - Δ n`. -/
def Δ (δ : K) : ℕ → K
  | 0 => 1
  | 1 => δ
  | n + 2 => δ * Δ δ (n + 1) - Δ δ n

@[simp] theorem Δ_zero (δ : K) : Δ δ 0 = 1 := rfl
@[simp] theorem Δ_one (δ : K) : Δ δ 1 = δ := rfl
theorem Δ_add_two (δ : K) (n : ℕ) : Δ δ (n + 2) = δ * Δ δ (n + 1) - Δ δ n := rfl

variable (T : TL K R)

/-- **The Jones–Wenzl idempotent** on the first `n` strands, by Wenzl's recursion. -/
noncomputable def f : ℕ → R
  | 0 => 1
  | 1 => 1
  | n + 2 => f (n + 1) - (Δ T.δ n / Δ T.δ (n + 1)) • (f (n + 1) * T.e (n + 1) * f (n + 1))

@[simp] theorem f_zero : f T 0 = 1 := rfl
@[simp] theorem f_one : f T 1 = 1 := rfl
theorem f_add_two (n : ℕ) :
    f T (n + 2) = f T (n + 1) - (Δ T.δ n / Δ T.δ (n + 1)) • (f T (n + 1) * T.e (n + 1) * f T (n + 1)) := rfl

/-- The loop values the recursion divides by, up to `f n`, are nonzero. -/
def Good (n : ℕ) : Prop := ∀ k, k < n → Δ T.δ k ≠ 0

theorem Good.mono {n m : ℕ} (h : Good T n) (hm : m ≤ n) : Good T m := fun k hk => h k (lt_of_lt_of_le hk hm)

/-! ### `f n` only involves the first `n` strands -/

/-- `f n` commutes with every `e j` it does not touch: `j ≥ n + 1`. -/
theorem f_comm (n : ℕ) : ∀ j, n + 1 ≤ j → j < T.N → f T n * T.e j = T.e j * f T n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj hjN
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp
    | m + 2, ih =>
      have h1 := ih (m + 1) (by omega) j (by omega) hjN
      have h2 : T.e (m + 1) * T.e j = T.e j * T.e (m + 1) := T.far (m + 1) j (by omega) (by omega) hjN
      set g := f T (m + 1)
      set E := T.e (m + 1)
      have h3 : g * E * g * T.e j = T.e j * (g * E * g) := by
        calc g * E * g * T.e j = g * E * (g * T.e j) := by simp only [mul_assoc]
          _ = g * (E * T.e j) * g := by rw [h1]; simp only [mul_assoc]
          _ = (g * T.e j) * E * g := by rw [h2]; simp only [mul_assoc]
          _ = T.e j * (g * E * g) := by rw [h1]; simp only [mul_assoc]
      rw [f_add_two, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h1, h3]

/-! ### The key identity -/

/-- **The one real step.**  `e (n + 1) * f (n + 1) * e (n + 1) = (Δ (n + 1) / Δ n) • f n * e (n + 1)`, given that
`f n` is idempotent (this is where the induction closes). -/
theorem key (n : ℕ) (hN : n + 1 < T.N) (hΔ : Good T (n + 1)) (hidem : f T n * f T n = f T n) :
    T.e (n + 1) * f T (n + 1) * T.e (n + 1) = (Δ T.δ (n + 1) / Δ T.δ n) • (f T n * T.e (n + 1)) := by
  match n, hidem with
  | 0, _ =>
    show T.e 1 * f T 1 * T.e 1 = (Δ T.δ 1 / Δ T.δ 0) • (f T 0 * T.e 1)
    rw [f_one, f_zero, mul_one, one_mul, Δ_one, Δ_zero, div_one]
    exact T.sq 1 le_rfl hN
  | k + 1, hidem =>
    -- f (k + 2) = g - c • g E g with g = f (k + 1), E = e (k + 1); and e = e (k + 2) commutes with g
    set g := f T (k + 1) with hg
    set E := T.e (k + 1)
    set e := T.e (k + 2)
    have hc : g * e = e * g := f_comm T (k + 1) (k + 2) le_rfl hN
    have hee : e * e = T.δ • e := T.sq (k + 2) (by omega) hN
    have hdown : e * E * e = e := T.down (k + 1) (by omega) hN
    have hΔk1 : Δ T.δ (k + 1) ≠ 0 := hΔ (k + 1) (by omega)
    have t1 : e * g * e = T.δ • (g * e) := by rw [← hc, mul_assoc, hee, mul_smul_comm]
    have t2 : e * (g * E * g) * e = g * e := by
      calc e * (g * E * g) * e = (e * g) * E * (g * e) := by simp only [mul_assoc]
        _ = (g * e) * E * (e * g) := by rw [hc]
        _ = g * (e * E * e) * g := by simp only [mul_assoc]
        _ = g * e * g := by rw [hdown]
        _ = g * g * e := by rw [mul_assoc, ← hc, ← mul_assoc]
        _ = g * e := by rw [hidem]
    rw [f_add_two]
    calc e * (g - (Δ T.δ k / Δ T.δ (k + 1)) • (g * E * g)) * e
        = e * g * e - (Δ T.δ k / Δ T.δ (k + 1)) • (e * (g * E * g) * e) := by
          rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      _ = (T.δ - Δ T.δ k / Δ T.δ (k + 1)) • (g * e) := by rw [t1, t2, sub_smul]
      _ = (Δ T.δ (k + 2) / Δ T.δ (k + 1)) • (g * e) := by
          congr 1
          rw [Δ_add_two]
          field_simp

/-- Absorption one step down: `f (n + 1)` swallows `f n` on either side, given that `f n` is idempotent. -/
theorem absorb_succ (n : ℕ) (hidem : f T n * f T n = f T n) :
    f T (n + 1) * f T n = f T (n + 1) ∧ f T n * f T (n + 1) = f T (n + 1) := by
  match n, hidem with
  | 0, _ => simp
  | m + 1, hidem =>
    set g := f T (m + 1)
    set E := T.e (m + 1)
    rw [f_add_two]
    constructor
    · rw [sub_mul, smul_mul_assoc, hidem, mul_assoc (g * E), hidem]
    · rw [mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, hidem]

/-! ### Idempotence and annihilation, by the classical induction -/

/-- **The Jones–Wenzl properties.**  For every `n` up to the number of strands whose loop values are nonzero, `f n`
is an idempotent and every cap–cup `e i` on its strands (`1 ≤ i < n`) kills it from either side. -/
theorem main (n : ℕ) (hN : n ≤ T.N) (hΔ : Good T n) :
    f T n * f T n = f T n ∧ ∀ i, 1 ≤ i → i < n → T.e i * f T n = 0 ∧ f T n * T.e i = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => exact ⟨by simp, fun i h1 h2 => absurd h2 (by omega)⟩
    | 1, _ => exact ⟨by simp, fun i h1 h2 => absurd h2 (by omega)⟩
    | m + 2, ih =>
      obtain ⟨hg, hann⟩ := ih (m + 1) (by omega) (by omega) (hΔ.mono T (by omega))
      obtain ⟨hfm, -⟩ := ih m (by omega) (by omega) (hΔ.mono T (by omega))
      have hkey := key T m (by omega) (hΔ.mono T (by omega)) hfm
      obtain ⟨hab1, hab2⟩ := absorb_succ T m hfm
      have hcomm : f T m * T.e (m + 1) = T.e (m + 1) * f T m := f_comm T m (m + 1) le_rfl (by omega)
      set g := f T (m + 1)
      set E := T.e (m + 1)
      set c := Δ T.δ m / Δ T.δ (m + 1)
      set d := Δ T.δ (m + 1) / Δ T.δ m
      have hcd : c * d = 1 := by
        have h0 : Δ T.δ m ≠ 0 := hΔ m (by omega)
        have h1 : Δ T.δ (m + 1) ≠ 0 := hΔ (m + 1) (by omega)
        simp only [c, d]; field_simp
      -- `E g E = d • f m E`, so `E g E g = d • E g` and `g E g E = d • g E`
      have hEgEg : E * g * E * g = d • (E * g) := by
        calc E * g * E * g = (d • (f T m * E)) * g := by rw [hkey]
          _ = d • (E * (f T m * g)) := by rw [smul_mul_assoc, hcomm, mul_assoc]
          _ = d • (E * g) := by rw [hab2]
      have hgEgE : g * E * g * E = d • (g * E) := by
        calc g * E * g * E = g * (E * g * E) := by simp only [mul_assoc]
          _ = d • ((g * f T m) * E) := by rw [hkey, mul_smul_comm, mul_assoc]
          _ = d • (g * E) := by rw [hab1]
      have hgh : g * (g * E * g) = g * E * g := by
        calc g * (g * E * g) = (g * g) * E * g := by simp only [mul_assoc]
          _ = g * E * g := by rw [hg]
      have hhg : g * E * g * g = g * E * g := by rw [mul_assoc, hg]
      have hhh : (g * E * g) * (g * E * g) = d • (g * E * g) := by
        calc (g * E * g) * (g * E * g) = g * E * (g * g) * E * g := by simp only [mul_assoc]
          _ = (g * E * g * E) * g := by rw [hg]
          _ = d • (g * E * g) := by rw [hgEgE, smul_mul_assoc]
      have hf : f T (m + 2) = g - c • (g * E * g) := f_add_two T m
      refine ⟨?_, fun i hi1 hi2 => ?_⟩
      · rw [hf]
        set h := g * E * g
        calc (g - c • h) * (g - c • h) = g * g - c • (g * h) - c • (h * g) + (c * c) • (h * h) := by
              simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]; abel
          _ = g - c • h - c • h + (c * c) • (d • h) := by rw [hg, hgh, hhg, hhh]
          _ = g - c • h := by rw [smul_smul, mul_assoc, hcd, mul_one]; abel
      · rw [hf]
        by_cases hi : i < m + 1
        · obtain ⟨hl, hr⟩ := hann i hi1 hi
          constructor
          · calc T.e i * (g - c • (g * E * g)) = T.e i * g - c • ((T.e i * g) * E * g) := by
                  rw [mul_sub, mul_smul_comm]; simp only [mul_assoc]
              _ = 0 := by rw [hl]; simp
          · calc (g - c • (g * E * g)) * T.e i = g * T.e i - c • (g * E * (g * T.e i)) := by
                  rw [sub_mul, smul_mul_assoc]; simp only [mul_assoc]
              _ = 0 := by rw [hr]; simp
        · have hi' : i = m + 1 := by omega
          subst hi'
          constructor
          · calc E * (g - c • (g * E * g)) = E * g - c • (E * g * E * g) := by
                  rw [mul_sub, mul_smul_comm]; simp only [mul_assoc]
              _ = 0 := by rw [hEgEg, smul_smul, hcd, one_smul, sub_self]
          · calc (g - c • (g * E * g)) * E = g * E - c • (g * E * g * E) := by
                  rw [sub_mul, smul_mul_assoc]
              _ = 0 := by rw [hgEgE, smul_smul, hcd, one_smul, sub_self]

theorem idem (n : ℕ) (hN : n ≤ T.N) (hΔ : Good T n) : f T n * f T n = f T n := (main T n hN hΔ).1

theorem e_mul_f (n : ℕ) (hN : n ≤ T.N) (hΔ : Good T n) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) :
    T.e i * f T n = 0 := ((main T n hN hΔ).2 i hi1 hi2).1

theorem f_mul_e (n : ℕ) (hN : n ≤ T.N) (hΔ : Good T n) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) :
    f T n * T.e i = 0 := ((main T n hN hΔ).2 i hi1 hi2).2

/-! ### Words, and the ideal the cap–cups generate -/

/-- The product `e l₁ * e l₂ * ⋯` of a list of letters. -/
def word (l : List ℕ) : R := (l.map T.e).prod

@[simp] theorem word_nil : word T [] = 1 := by simp [word]
theorem word_cons (i : ℕ) (l : List ℕ) : word T (i :: l) = T.e i * word T l := by simp [word]
theorem word_append (l l' : List ℕ) : word T (l ++ l') = word T l * word T l' := by
  simp [word, List.map_append, List.prod_append]

/-- Every letter of `l` names a cap–cup on the first `n` strands: `1 ≤ i < n`. -/
def InRange (n : ℕ) (l : List ℕ) : Prop := ∀ i ∈ l, 1 ≤ i ∧ i < n

theorem InRange.append {n : ℕ} {l l' : List ℕ} (h : InRange n l) (h' : InRange n l') : InRange n (l ++ l') := by
  intro i hi; rcases List.mem_append.1 hi with hi | hi; exacts [h i hi, h' i hi]

theorem InRange.mono {n m : ℕ} {l : List ℕ} (h : InRange m l) (hm : m ≤ n) : InRange n l :=
  fun i hi => ⟨(h i hi).1, lt_of_lt_of_le (h i hi).2 hm⟩

/-- Nonempty words in `e 1, …, e (n - 1)`. -/
def words (n : ℕ) : Set R := {x | ∃ l : List ℕ, l ≠ [] ∧ InRange n l ∧ x = word T l}

/-- All words in `e 1, …, e (n - 1)`, the empty one included. -/
def allWords (n : ℕ) : Set R := {x | ∃ l : List ℕ, InRange n l ∧ x = word T l}

/-- The ideal of the `n`-strand algebra generated by its cap–cups: the span of the nonempty words. -/
def I (n : ℕ) : Submodule K R := Submodule.span K (words T n)

/-- The `n`-strand algebra: the span of all words in `e 1, …, e (n - 1)`. -/
def A (n : ℕ) : Submodule K R := Submodule.span K (allWords T n)

omit [Algebra K R] in
private theorem mul_mem_span' {S₁ S₂ S₃ : Set R} [Algebra K R] (h : ∀ a ∈ S₁, ∀ b ∈ S₂, a * b ∈ S₃) {x y : R}
    (hx : x ∈ Submodule.span K S₁) (hy : y ∈ Submodule.span K S₂) : x * y ∈ Submodule.span K S₃ := by
  have hxy := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at hxy
  exact Submodule.span_mono (by rintro _ ⟨a, ha, b, hb, rfl⟩; exact h a ha b hb) hxy

theorem I_le_A (n : ℕ) : I T n ≤ A T n :=
  Submodule.span_mono fun _ ⟨l, _, hl, hx⟩ => ⟨l, hl, hx⟩

theorem one_mem_A (n : ℕ) : (1 : R) ∈ A T n :=
  Submodule.subset_span ⟨[], fun _ h => absurd h List.not_mem_nil, (word_nil T).symm⟩

theorem e_mem_I {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) : T.e i ∈ I T n :=
  Submodule.subset_span ⟨[i], List.cons_ne_nil _ _, by simp [InRange, hi1, hi2], by simp [word]⟩

theorem I_mono {m n : ℕ} (h : m ≤ n) : I T m ≤ I T n :=
  Submodule.span_mono fun _ ⟨l, hne, hl, hx⟩ => ⟨l, hne, hl.mono h, hx⟩

theorem A_mul_I {n : ℕ} {x y : R} (hx : x ∈ A T n) (hy : y ∈ I T n) : x * y ∈ I T n :=
  mul_mem_span' (S₁ := allWords T n) (S₂ := words T n) (S₃ := words T n) (fun _ ⟨l, hl, ha⟩ _ ⟨l', hne, hl', hb⟩ =>
    ⟨l ++ l', by simp [hne], hl.append hl', by rw [ha, hb, word_append]⟩) hx hy

theorem I_mul_A {n : ℕ} {x y : R} (hx : x ∈ I T n) (hy : y ∈ A T n) : x * y ∈ I T n :=
  mul_mem_span' (S₁ := words T n) (S₂ := allWords T n) (S₃ := words T n) (fun _ ⟨l, hne, hl, ha⟩ _ ⟨l', hl', hb⟩ =>
    ⟨l ++ l', by simp [hne], hl.append hl', by rw [ha, hb, word_append]⟩) hx hy

/-- `f n = 1 + (an element of the ideal)`: the recursion only ever adds words in the cap–cups. -/
theorem f_sub_one_mem (n : ℕ) : f T n - 1 ∈ I T n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp
    | m + 2, ih =>
      have hg : f T (m + 1) - 1 ∈ I T (m + 2) := I_mono T (by omega) (ih (m + 1) (by omega))
      have hgA : f T (m + 1) ∈ A T (m + 2) := by
        have := Submodule.add_mem _ (I_le_A T _ hg) (one_mem_A T (m + 2)); simpa using this
      have hE : T.e (m + 1) ∈ I T (m + 2) := e_mem_I T (by omega) (by omega)
      have h3 : f T (m + 1) * T.e (m + 1) * f T (m + 1) ∈ I T (m + 2) :=
        I_mul_A T (A_mul_I T hgA hE) hgA
      rw [f_add_two, sub_right_comm]
      exact Submodule.sub_mem _ hg (Submodule.smul_mem _ _ h3)

theorem f_mem_A (n : ℕ) : f T n ∈ A T n := by
  have := Submodule.add_mem _ (I_le_A T _ (f_sub_one_mem T n)) (one_mem_A T n); simpa using this

/-- The ideal kills `f n` on both sides: a nonempty word starts and ends with a cap–cup. -/
theorem I_mul_f {n : ℕ} (hN : n ≤ T.N) (hΔ : Good T n) {y : R} (hy : y ∈ I T n) :
    y * f T n = 0 ∧ f T n * y = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hne, hl, rfl⟩ := hx
    constructor
    · rw [← List.dropLast_append_getLast hne, word_append, mul_assoc]
      have hlast := hl _ (List.getLast_mem hne)
      simp [word, e_mul_f T n hN hΔ hlast.1 hlast.2]
    · obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hi := hl i List.mem_cons_self
      rw [word_cons, ← mul_assoc, f_mul_e T n hN hΔ hi.1 hi.2, zero_mul]
  | zero => simp
  | add x y _ _ hx hy => exact ⟨by rw [add_mul, hx.1, hy.1, add_zero], by rw [mul_add, hx.2, hy.2, add_zero]⟩
  | smul a x _ hx => exact ⟨by rw [smul_mul_assoc, hx.1, smul_zero], by rw [mul_smul_comm, hx.2, smul_zero]⟩

/-- **Absorption.**  `f n` swallows every smaller Jones–Wenzl idempotent on either side. -/
theorem absorb {m n : ℕ} (hmn : m ≤ n) (hN : n ≤ T.N) (hΔ : Good T n) :
    f T n * f T m = f T n ∧ f T m * f T n = f T n := by
  have h := I_mul_f T hN hΔ (I_mono T hmn (f_sub_one_mem T m))
  constructor
  · have := h.2; rwa [mul_sub, mul_one, sub_eq_zero] at this
  · have := h.1; rwa [sub_mul, one_mul, sub_eq_zero] at this

/-- **Uniqueness.**  `f n` is the only element of the form `1 + (ideal)` that the cap–cups kill from the right:
anything else with those two properties equals it. -/
theorem unique {n : ℕ} (hN : n ≤ T.N) (hΔ : Good T n) {p : R} (hp : p - 1 ∈ I T n)
    (hkill : ∀ i, 1 ≤ i → i < n → p * T.e i = 0) : p = f T n := by
  have hpI : ∀ y ∈ I T n, p * y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hne, hl, rfl⟩ := hx
      obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hi := hl i List.mem_cons_self
      rw [word_cons, ← mul_assoc, hkill i hi.1 hi.2, zero_mul]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul a x _ hx => rw [mul_smul_comm, hx, smul_zero]
  have h1 : p * f T n = p := by
    have := hpI _ (f_sub_one_mem T n); rwa [mul_sub, mul_one, sub_eq_zero] at this
  have h2 : p * f T n = f T n := by
    have := (I_mul_f T hN hΔ hp).1; rwa [sub_mul, one_mul, sub_eq_zero] at this
  rw [← h1, h2]

/-- Every element of the `n`-strand algebra is a scalar plus an element of the ideal. -/
theorem A_decomp {n : ℕ} {x : R} (hx : x ∈ A T n) : ∃ c : K, x - c • 1 ∈ I T n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    rcases l with _ | ⟨i, t⟩
    · exact ⟨1, by simp⟩
    · have hw : word T (i :: t) ∈ I T n :=
        Submodule.subset_span (show word T (i :: t) ∈ words T n from ⟨i :: t, List.cons_ne_nil _ _, hl, rfl⟩)
      exact ⟨0, by simpa using hw⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx; obtain ⟨c', hc'⟩ := hy
    exact ⟨c + c', by have := Submodule.add_mem _ hc hc'; rwa [add_smul, add_sub_add_comm]⟩
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    exact ⟨a * c, by have := Submodule.smul_mem _ a hc; rwa [smul_sub, smul_smul] at this⟩

/-- **The `n`-strand algebra acts on `f n` by scalars**: whatever `x` is, `x f n` and `f n x` are the same multiple
of `f n` (the augmentation of `x`).  This is the fact the bubble move rests on. -/
theorem A_mul_f {n : ℕ} (hN : n ≤ T.N) (hΔ : Good T n) {x : R} (hx : x ∈ A T n) :
    ∃ c : K, x * f T n = c • f T n ∧ f T n * x = c • f T n := by
  obtain ⟨c, hc⟩ := A_decomp T hx
  obtain ⟨h1, h2⟩ := I_mul_f T hN hΔ hc
  refine ⟨c, ?_, ?_⟩
  · rwa [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h1
  · rwa [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h2

/-! ### The trace of `f n` is the loop value -/

/-- A Markov trace on the Temperley–Lieb structure: normalised, cyclic, and closing the strand `n + 1` of an
element of the `n`-strand algebra multiplies by the loop value. -/
structure Markov (T : TL K R) where
  τ : R →ₗ[K] K
  one : τ 1 = 1
  cyc : ∀ x y, τ (x * y) = τ (y * x)
  markov : ∀ n, 1 ≤ n → n < T.N → ∀ x ∈ A T n, T.δ * τ (x * T.e n) = τ x

/-- **The closure of `f n` is the loop value**: with the unnormalised trace `δ ^ n τ`, `tr (f n) = Δ n`. -/
theorem trace_f (M : Markov T) (n : ℕ) (hN : n ≤ T.N) (hΔ : Good T n) : T.δ ^ n * M.τ (f T n) = Δ T.δ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [M.one]
    | 1, _ => simp [M.one]
    | m + 2, ih =>
      have h1 := ih (m + 1) (by omega) (by omega) (hΔ.mono T (by omega))
      have hg : f T (m + 1) * f T (m + 1) = f T (m + 1) := idem T (m + 1) (by omega) (hΔ.mono T (by omega))
      have hmk : T.δ * M.τ (f T (m + 1) * T.e (m + 1)) = M.τ (f T (m + 1)) :=
        M.markov (m + 1) (by omega) (by omega) _ (f_mem_A T (m + 1))
      have hcyc : M.τ (f T (m + 1) * T.e (m + 1) * f T (m + 1)) = M.τ (f T (m + 1) * T.e (m + 1)) := by
        rw [M.cyc, ← mul_assoc, hg]
      have hΔ1 : Δ T.δ (m + 1) ≠ 0 := hΔ (m + 1) (by omega)
      have e1 : T.δ ^ (m + 2) * M.τ (f T (m + 1)) = T.δ * Δ T.δ (m + 1) := by rw [← h1]; ring
      have e2 : T.δ ^ (m + 2) * M.τ (f T (m + 1) * T.e (m + 1)) = Δ T.δ (m + 1) := by rw [← h1, ← hmk]; ring
      rw [f_add_two, map_sub, map_smul, hcyc, smul_eq_mul, Δ_add_two]
      calc T.δ ^ (m + 2) * (M.τ (f T (m + 1)) - Δ T.δ m / Δ T.δ (m + 1) * M.τ (f T (m + 1) * T.e (m + 1)))
          = T.δ ^ (m + 2) * M.τ (f T (m + 1))
              - Δ T.δ m / Δ T.δ (m + 1) * (T.δ ^ (m + 2) * M.τ (f T (m + 1) * T.e (m + 1))) := by ring
        _ = T.δ * Δ T.δ (m + 1) - Δ T.δ m := by rw [e1, e2, div_mul_cancel₀ _ hΔ1]

/-! ### In the engine's variable

With `δ = -(A² + A⁻²)`, `A ≠ 0` and `A⁴ ≠ 1` (so that the engine's quantum integers are defined), the loop values
are the engine's `loop A n = (-1)^n [n + 1]`, so the closure of `f n` is exactly the number `skein/modjones.py`
divides by. -/

section Engine

private theorem zpow_two_mul (A : K) (k : ℕ) : A ^ (((2 * k : ℕ) : ℤ)) = (A ^ (2 : ℤ)) ^ k := by
  rw [← zpow_natCast, ← zpow_mul]; push_cast; ring_nf

private theorem zpow_neg_two_mul (A : K) (k : ℕ) : A ^ (-(((2 * k : ℕ) : ℤ))) = ((A ^ (2 : ℤ)) ^ k)⁻¹ := by
  rw [zpow_neg, zpow_two_mul]

variable [DecidableEq K]

/-- The engine's quantum integers satisfy `[n + 2] = (A² + A⁻²) [n + 1] - [n]`, over any field. -/
theorem engine_qint_rec (A : K) (hA : A ≠ 0) (n : ℕ) :
    Engine.qint A (n + 2) = (A ^ (2 : ℤ) + A ^ (-2 : ℤ)) * Engine.qint A (n + 1) - Engine.qint A n := by
  simp only [Engine.qint, zpow_two_mul, zpow_neg_two_mul]
  have hu : A ^ (2 : ℤ) ≠ 0 := zpow_ne_zero _ hA
  have hm2 : A ^ (-2 : ℤ) = (A ^ (2 : ℤ))⁻¹ := by rw [zpow_neg]
  rw [hm2]
  set u := A ^ (2 : ℤ)
  by_cases hd : u - u⁻¹ = 0
  · simp [hd]
  · field_simp
    ring

/-- **The loop values are the engine's**: `Δ (-(A² + A⁻²)) n = (-1)^n [n + 1] = Engine.loop A n`. -/
theorem Δ_eq_loop (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (n : ℕ) :
    Δ (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) n = Engine.loop A n := by
  have q1 : Engine.qint A 1 = 1 := by
    rw [show Engine.qint A 1 = (A ^ (2 : ℤ) - A ^ (-2 : ℤ)) / (A ^ (2 : ℤ) - A ^ (-2 : ℤ)) by simp [Engine.qint]]
    exact div_self h4
  have q0 : Engine.qint A 0 = 0 := by simp [Engine.qint]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [Engine.loop, q1]
    | 1, _ =>
      have := engine_qint_rec A hA 0
      simp only [zero_add, q1, q0, mul_one, sub_zero] at this
      simp [Engine.loop, this]
    | m + 2, ih =>
      rw [Δ_add_two, ih (m + 1) (by omega), ih m (by omega), Engine.loop, Engine.loop, Engine.loop,
        engine_qint_rec A hA (m + 1)]
      ring

end Engine

end JW
end JonesRec

-- No `sorry`: each prints only Lean's three standard axioms.
#print axioms JonesRec.JW.key
#print axioms JonesRec.JW.main
#print axioms JonesRec.JW.absorb
#print axioms JonesRec.JW.unique
#print axioms JonesRec.JW.A_mul_f
#print axioms JonesRec.JW.trace_f
#print axioms JonesRec.JW.Δ_eq_loop
